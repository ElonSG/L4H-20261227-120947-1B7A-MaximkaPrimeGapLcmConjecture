use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::{BufWriter, Write};

fn gcd(mut left: u64, mut right: u64) -> u64 {
    while right != 0 {
        (left, right) = (right, left % right);
    }
    left
}

fn prime_sieve(bound: usize) -> Vec<u64> {
    let mut composite = vec![false; bound + 1];
    let mut primes = Vec::new();
    for value in 2..=bound {
        if !composite[value] {
            primes.push(value as u64);
            if value <= bound / value {
                for multiple in (value * value..=bound).step_by(value) {
                    composite[multiple] = true;
                }
            }
        }
    }
    primes
}

fn is_prime(value: u64, primes: &[u64]) -> bool {
    value >= 2
        && primes
            .iter()
            .take_while(|&&prime| prime <= value / prime)
            .all(|&prime| value % prime != 0)
}

fn greatest_power(prime: u64, bound: u64) -> u64 {
    let mut power = prime;
    while power <= bound / prime {
        power *= prime;
    }
    power
}

fn ceil_root(value: u128, degree: u32) -> u128 {
    let mut low = 1u128;
    let mut high = 1u128 << (128 / degree + 1);
    while low < high {
        let middle = low + (high - low) / 2;
        match middle.checked_pow(degree) {
            Some(power) if power < value => low = middle + 1,
            _ => high = middle,
        }
    }
    low
}

fn candidate_bound(width: u64, prime_powers: &[u64]) -> (u64, u32, Vec<u128>) {
    let span = width - 2;
    let mut best = (u64::MAX, 0, Vec::new());
    for selected in 3..=12u32 {
        let mut factors = prime_powers.to_vec();
        for step in 1..selected {
            let count = selected - step;
            let sum = u64::from(step.min(count)) * span;
            let base = sum / u64::from(count);
            let excess = sum % u64::from(count);
            for index in 0..u64::from(count) {
                factors.push(base + u64::from(index < excess));
            }
        }
        let mut chunks = vec![1u128];
        for factor in factors {
            let current = chunks.last_mut().unwrap();
            if let Some(product) = current.checked_mul(u128::from(factor)) {
                *current = product;
            } else {
                chunks.push(u128::from(factor));
            }
        }
        let high_count = chunks.iter().map(|&chunk| ceil_root(chunk, selected)).product::<u128>();
        let low_count = u128::from(span).pow(selected - 2);
        if let Ok(bound) = u64::try_from(low_count.max(high_count) + u128::from(width)) {
            if bound < best.0 {
                best = (bound, selected, chunks);
            }
        }
    }
    assert_ne!(best.1, 0);
    best
}

fn bounded_divisors(primes: &[u64], span: u64, bound: u64) -> Vec<u64> {
    let mut divisors = vec![1];
    for &prime in primes {
        let prior_count = divisors.len();
        let largest = greatest_power(prime, span);
        let mut power = prime;
        loop {
            for index in 0..prior_count {
                let factor = divisors[index];
                if factor <= bound / power {
                    divisors.push(factor * power);
                }
            }
            if power == largest {
                break;
            }
            power *= prime;
        }
    }
    divisors.sort_unstable();
    divisors
}

fn halves(primes: &[u64], span: u64, bound: u64) -> ([Vec<u64>; 2], u128) {
    let mut split = [Vec::new(), Vec::new()];
    let mut options = [1u128; 2];
    for &prime in primes {
        let target = usize::from(options[1] < options[0]);
        split[target].push(prime);
        let mut count = 1;
        let mut power = 1;
        while power <= span / prime {
            count += 1;
            power *= prime;
        }
        options[target] *= count;
    }
    let [left, right] = split.map(|list| bounded_divisors(&list, span, bound));
    let mut after = right.len();
    let mut count = 0;
    for &value in &left {
        let limit = bound / value;
        while after > 0 && right[after - 1] > limit {
            after -= 1;
        }
        count += after as u128;
    }
    ([left, right], count)
}

fn covered_by_partners(center: u64, partners: impl Iterator<Item = u64>) -> bool {
    let mut combined = 1;
    for partner in partners {
        if partner == center {
            continue;
        }
        let piece = gcd(center, center.abs_diff(partner));
        combined = combined / gcd(combined, piece) * piece;
        if combined == center {
            return true;
        }
    }
    false
}

fn first_survivor(value: u64, radius: u64, possible_primes: &[u64]) -> bool {
    let mut remaining = value;
    for &prime in possible_primes {
        if prime > radius {
            break;
        }
        let mut power = 1u64;
        while remaining % prime == 0 {
            remaining /= prime;
            power *= prime;
        }
        if power > radius {
            return false;
        }
        if remaining == 1 {
            return true;
        }
    }
    false
}

fn adjacent_gap(center: u64, width: u64, primes: &[u64]) -> Option<(u64, u64)> {
    if is_prime(center, primes) {
        return None;
    }
    let first_possible = center.saturating_sub(width - 1).max(2);
    let left = (first_possible..center).rev().find(|&p| is_prime(p, primes))?;
    let right = (center + 1..=left + width).find(|&p| is_prime(p, primes))?;
    Some((left, right))
}

fn main() {
    let mut args = std::env::args().skip(1);
    let width: u64 = args.next().expect("width cutoff").parse().unwrap();
    let mode = args.next().expect("count or verify");
    let manifest = args.next();
    assert!((114..=192).contains(&width) && args.next().is_none());
    assert!(matches!(mode.as_str(), "count" | "verify"));
    let span = width - 2;
    let small_primes = prime_sieve(span as usize);
    let prime_powers: Vec<_> = small_primes.iter().map(|&p| greatest_power(p, span)).collect();
    let (bound, selected, chunks) = candidate_bound(width, &prime_powers);
    let ([left, right], divisor_count) = halves(&small_primes, span, bound);
    println!("cutoff {width}; subset {selected}; chunks {chunks:?}; candidate bound {bound}");
    println!("divisors including 1: {divisor_count}; halves: {} and {}", left.len(), right.len());
    if mode == "count" {
        return;
    }
    assert!(divisor_count <= 750_000_000, "verification resource limit");
    let mut divisors = Vec::with_capacity(divisor_count as usize);
    let mut after = right.len();
    for value in left {
        let limit = bound / value;
        while after > 0 && right[after - 1] > limit {
            after -= 1;
        }
        divisors.extend(right[..after].iter().map(|&factor| factor * value));
    }
    assert_eq!(divisors.len() as u128, divisor_count);
    drop(right);
    divisors.sort_unstable();
    // Any searched endpoint is at most bound + width. Trial division includes every possible divisor.
    let prime_bound = ceil_root((bound + width) as u128, 2);
    let trial_primes = prime_sieve(prime_bound as usize);
    println!("trial prime bound {prime_bound}");

    let mut first = 0;
    let mut after = 0;
    let mut candidates = 0u64;
    let mut largest_candidate = 0;
    let mut gaps = BTreeSet::new();
    for &center in &divisors[1..] {
        while divisors[first] + span < center {
            first += 1;
        }
        while after < divisors.len() && divisors[after] <= center + span {
            after += 1;
        }
        if !covered_by_partners(center, divisors[first..after].iter().copied()) {
            continue;
        }
        candidates += 1;
        largest_candidate = center;
        if let Some(gap) = adjacent_gap(center, width, &trial_primes) {
            gaps.insert(gap);
        }
    }
    println!("symmetric offset candidates {candidates}; largest {largest_candidate}; gaps {}", gaps.len());

    let mut manifest = manifest.map(|path| BufWriter::new(File::create(path).unwrap()));
    let mut largest_endpoint = 0;
    let mut gaps_by_width = BTreeMap::<u64, u64>::new();
    for (p, q) in gaps {
        *gaps_by_width.entry(q - p).or_default() += 1;
        let first_round: Vec<_> = (p + 1..q)
            .filter(|&value| first_survivor(value, (value - p - 1).max(q - value - 1), &small_primes))
            .collect();
        let second_round: Vec<_> = first_round
            .iter()
            .copied()
            .filter(|&value| covered_by_partners(value, first_round.iter().copied()))
            .collect();
        largest_endpoint = largest_endpoint.max(q);
        if let Some(output) = &mut manifest {
            writeln!(output, "{p}\t{q}\t{first_round:?}\t{second_round:?}").unwrap();
        }
        assert!(second_round.is_empty(), "counterexample ({p}, {q}), T(A)={first_round:?}, T²(A)={second_round:?}");
    }
    if let Some(output) = &mut manifest {
        output.flush().unwrap();
    }
    println!("largest right endpoint {largest_endpoint}");
    println!("gaps checked by width: {gaps_by_width:?}");
    println!("no second survivors through width {width}");
}
