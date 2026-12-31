use std::collections::BTreeMap;
use std::io::{self, BufRead};

fn prime(value: u64) -> bool {
    match value {
        0 | 1 => return false,
        2 | 3 => return true,
        _ => {}
    }
    if value % 2 == 0 || value % 3 == 0 {
        return false;
    }
    for divisor in (5..).step_by(6).take_while(|&d| d <= value / d) {
        if value % divisor == 0 || value % (divisor + 2) == 0 {
            return false;
        }
    }
    true
}

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn direct_round(values: &[u64]) -> Vec<u64> {
    values.iter().copied().filter(|&candidate| {
        // gcd(candidate, lcm(others)) is the lcm of the bounded gcd pieces.
        let covered = values.iter().copied().filter(|&value| value != candidate)
            .map(|value| gcd(candidate, value))
            .fold(1, |partial, piece| partial / gcd(partial, piece) * piece);
        covered == candidate
    }).collect()
}

fn parse_list(field: &str) -> Vec<u64> {
    let body = field.strip_prefix('[').unwrap().strip_suffix(']').unwrap();
    if body.is_empty() {
        return Vec::new();
    }
    body.split(", ").map(|value| value.parse().unwrap()).collect()
}

fn main() {
    let cutoff: u64 = std::env::args().nth(1).expect("width cutoff").parse().unwrap();
    // This positive control is a known two-pass survivor in a general interval.
    let control: Vec<_> = (35..46).collect();
    assert_eq!(direct_round(&direct_round(&control)), [35, 42, 45]);
    let mut previous = None;
    let mut width_counts = BTreeMap::<u64, u64>::new();
    let mut count = 0;
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split('\t').collect();
        let [left, right, first, second]: [&str; 4] = fields.try_into().expect("four columns");
        let (p, q): (u64, u64) = (left.parse().unwrap(), right.parse().unwrap());
        assert!(p < q && q - p <= cutoff);
        if let Some(gap) = previous {
            assert!(gap < (p, q));
        }
        assert!(prime(p) && prime(q));
        assert!(!(p + 1..q).any(prime));
        let interval: Vec<_> = (p + 1..q).collect();
        let first_round = direct_round(&interval);
        assert_eq!(first_round, parse_list(first), "first round at ({p}, {q})");
        let second_round = direct_round(&first_round);
        assert_eq!(second_round, parse_list(second), "second round at ({p}, {q})");
        assert!(second_round.is_empty());
        previous = Some((p, q));
        *width_counts.entry(q - p).or_default() += 1;
        count += 1;
    }
    assert!(count > 0);
    println!("control interval 35 through 45: second round [35, 42, 45]");
    println!("{count} sorted distinct adjacent-prime gaps, zero second survivors; last gap {previous:?}");
    println!("gaps checked by width: {width_counts:?}");
}
