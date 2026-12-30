use std::time::Instant;

#[cfg(any(arc_mutex, rc_cell))]
mod shared_nodes;
#[cfg(any(arc_mutex, rc_cell))]
use shared_nodes::List;
#[cfg(not(any(arc_mutex, rc_cell)))]
use std::collections::LinkedList as List;

fn exercise(n: i64, trial: i32) {
    let start = Instant::now();
    let mut xs = List::new();
    for i in 0..n {
        xs.push_back(i);
    }
    let appended = start.elapsed().as_nanos();
    {
        #[cfg(not(any(arc_mutex, rc_cell)))]
        let mut iter = xs.iter().copied();
        #[cfg(any(arc_mutex, rc_cell))]
        let mut iter = xs.iter();
        for i in 0..n {
            assert_eq!(iter.next(), Some(i));
        }
    }
    let visited = start.elapsed().as_nanos();
    for i in 0..n {
        assert_eq!(xs.pop_back().unwrap(), n - i - 1);
    }
    assert!(xs.is_empty());
    drop(xs);
    let elapsed = start.elapsed().as_nanos();
    if trial >= 0 {
        let walk = visited - appended;
        let remove = elapsed - visited;
        println!("{n} {trial} {elapsed} {appended} {walk} {remove}");
    }
}

fn main() {
    exercise(50, -1);
    for n in [400, 800, 1600, 10000, 100000] {
        for trial in 0..9 {
            exercise(n, trial);
        }
    }
}
