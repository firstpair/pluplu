//! Terms that differ only in which variables they mention.
//!
//! The reader notices rows that are equal but for a renaming of their variables
//! that keeps their order, and the fast kernel works such a term out only once.
//! A row knows which variables it mentions up to a certain number of them, and
//! beyond that only that there are more. So the variables here lie on both sides
//! of where that changes. For the rest the fast kernel finds out itself what a row
//! reads, as bits in four words and then as a list. That is the second round.
//!
//! Every case states P of a term and proves it with p of a term. The two are the
//! same, or the second mentions other variables or the same ones in another order.
//! The same shapes come before, with other variables. In half of the cases the
//! proof has the term as the body of a function that is applied: what the function
//! keeps of its variables is then unpacked again.
//!
//! The fast kernel must not give up a right one. It would if it took a term for a
//! copy that is none, and the exit code would not show that.
//!
//!   rustc --edition 2021 -O tests/copies.rs -o build/copies
//!   build/copies ./pluplu [JOBS [path/to/leanchecker]]
//!   build/copies --write FOLDER      only the files: good-*.ndjson and bad-*.ndjson
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{mpsc, Mutex};
use std::time::{Duration, Instant};

// Of the innermost binder, which has the number 0: known one by one below 22,
// in a second word below 53, not at all from there on.
const EDGES: &[i64] = &[0, 1, 20, 21, 22, 23, 51, 52, 53, 54, 55, 70];
// The fast kernel's words are for 63 variables each.
const FAR: &[i64] = &[0, 21, 52, 53, 61, 62, 63, 64, 125, 126, 127, 188, 189, 190, 251, 252, 253, 254, 320];

/// Python's random.Random, so that the cases stay those of the test before this one.
struct Python {
    state: [u32; 624],
    at: usize,
}

impl Python {
    fn new(seed: u32) -> Self {
        let mut s = [0u32; 624];
        s[0] = 19650218;
        for i in 1..624 {
            s[i] = 1812433253u32.wrapping_mul(s[i - 1] ^ (s[i - 1] >> 30)).wrapping_add(i as u32);
        }
        let mut i = 1;
        for _ in 0..624 {
            s[i] = (s[i] ^ (s[i - 1] ^ (s[i - 1] >> 30)).wrapping_mul(1664525)).wrapping_add(seed);
            i += 1;
            if i == 624 {
                s[0] = s[623];
                i = 1;
            }
        }
        for _ in 0..623 {
            s[i] = (s[i] ^ (s[i - 1] ^ (s[i - 1] >> 30)).wrapping_mul(1566083941)).wrapping_sub(i as u32);
            i += 1;
            if i == 624 {
                s[0] = s[623];
                i = 1;
            }
        }
        s[0] = 0x8000_0000;
        Python { state: s, at: 624 }
    }

    fn word(&mut self) -> u32 {
        if self.at == 624 {
            for i in 0..624 {
                let y = (self.state[i] & 0x8000_0000) | (self.state[(i + 1) % 624] & 0x7fff_ffff);
                self.state[i] = self.state[(i + 397) % 624] ^ (y >> 1) ^ if y & 1 == 1 { 0x9908_b0df } else { 0 };
            }
            self.at = 0;
        }
        let mut y = self.state[self.at];
        self.at += 1;
        y ^= y >> 11;
        y ^= (y << 7) & 0x9d2c_5680;
        y ^= (y << 15) & 0xefc6_0000;
        y ^ (y >> 18)
    }

    fn below(&mut self, n: usize) -> usize {
        let bits = usize::BITS - n.leading_zeros();
        loop {
            let r = (self.word() >> (32 - bits)) as usize;
            if r < n {
                return r;
            }
        }
    }

    fn choice<T: Copy>(&mut self, from: &[T]) -> T {
        from[self.below(from.len())]
    }

    fn shuffle<T>(&mut self, xs: &mut [T]) {
        for i in (1..xs.len()).rev() {
            let j = self.below(i + 1);
            xs.swap(i, j);
        }
    }

    fn sample<T: Copy>(&mut self, from: &[T], k: usize) -> Vec<T> {
        let n = from.len();
        let mut few = 21;
        if k > 5 {
            let mut power = 1;
            while power < 3 * k {
                power *= 4;
            }
            few += power;
        }
        if n <= few {
            let mut pool = from.to_vec();
            return (0..k)
                .map(|i| {
                    let j = self.below(n - i);
                    let x = pool[j];
                    pool[j] = pool[n - i - 1];
                    x
                })
                .collect();
        }
        let mut seen = HashSet::new();
        (0..k)
            .map(|_| loop {
                let j = self.below(n);
                if seen.insert(j) {
                    return from[j];
                }
            })
            .collect()
    }
}

// ---- terms with named variables: x0, x1, ... have these numbers, and the others come after
type Term = Rc<T>;
type Name = i64;
const A_: Name = 1000;
const B_: Name = 1001;
const D_: Name = 1002;
const Q_: Name = 1003;

enum T {
    Var(Name),
    Const(&'static str),
    Sort(u32),
    App(Term, Term),
    Bind(&'static str, Name, Term, Term),
    Let(Name, Term, Term, Term),
}

fn v(x: Name) -> Term {
    Rc::new(T::Var(x))
}
fn c(name: &'static str) -> Term {
    Rc::new(T::Const(name))
}
fn sort(l: u32) -> Term {
    Rc::new(T::Sort(l))
}
fn app(f: Term, x: Term) -> Term {
    Rc::new(T::App(f, x))
}
fn lam(x: Name, ty: Term, body: Term) -> Term {
    Rc::new(T::Bind("lam", x, ty, body))
}
fn pi(x: Name, ty: Term, body: Term) -> Term {
    Rc::new(T::Bind("forallE", x, ty, body))
}
fn a() -> Term {
    c("A")
}
fn g(x: Term, y: Term) -> Term {
    app(app(c("g"), x), y)
}
fn h(f: Term) -> Term {
    app(c("h"), f)
}

type Shape = fn(Term, Term, Term) -> Term;
/// What it is called, and which of the three variables count for its value.
const SHAPES: &[(&str, Shape, &[usize])] = &[
    ("pair", |x, y, _| g(x, y), &[0, 1]),
    ("left first", |x, y, z| g(g(x, y), z), &[0, 1, 2]),
    ("right first", |x, y, z| g(x, g(y, z)), &[0, 1, 2]),
    ("both sides", |x, y, z| g(g(x, y.clone()), g(y, z)), &[0, 1, 2]),
    ("under a binder", |x, y, z| h(lam(B_, a(), g(g(v(B_), x), g(y, z)))), &[0, 1, 2]),
    ("under two", |x, y, z| h(lam(B_, a(), h(lam(D_, a(), g(g(x, v(D_)), g(v(B_), g(y, z))))))), &[0, 1, 2]),
    ("in a let", |x, y, z| Rc::new(T::Let(B_, a(), x, g(g(v(B_), y), z))), &[0, 1, 2]),
    ("in a let's value", |x, y, z| h(lam(B_, a(), Rc::new(T::Let(D_, a(), g(x, y), g(g(v(D_), v(B_)), z))))), &[0, 1, 2]),
    ("in a domain", |x, y, z| app(lam(Q_, app(c("P"), g(x.clone(), y.clone())), z), app(c("p"), g(x, y))), &[2]),
];

fn statement(n: i64, term: &Term) -> Term {
    (0..n).fold(app(c("P"), term.clone()), |t, i| pi(i, a(), t))
}
fn proof(n: i64, term: &Term, applied: bool) -> Term {
    let term = if applied { app(lam(A_, a(), term.clone()), v(0)) } else { term.clone() };
    (0..n).fold(app(c("p"), term), |t, i| lam(i, a(), t))
}

// ---- an export in format 3.2
struct Export {
    text: String,
    names: HashMap<String, usize>,
    terms: HashMap<String, usize>,
}

impl Export {
    fn name(&mut self, s: &str) -> usize {
        if let Some(&n) = self.names.get(s) {
            return n;
        }
        let n = self.names.len() + 1;
        self.names.insert(s.to_string(), n);
        let _ = writeln!(self.text, r#"{{"in":{n},"str":{{"pre":0,"str":"{s}"}}}}"#);
        n
    }

    fn row(&mut self, what: String) -> usize {
        if let Some(&n) = self.terms.get(&what) {
            return n;
        }
        let n = self.terms.len();
        let _ = writeln!(self.text, r#"{{"ie":{n},{what}}}"#);
        self.terms.insert(what, n);
        n
    }

    fn term(&mut self, t: &T, scope: &mut Vec<Name>) -> usize {
        let what = match t {
            T::Var(x) => format!(r#""bvar":{}"#, scope.iter().rev().position(|y| y == x).expect("a variable without a binder")),
            T::Const(s) => format!(r#""const":{{"name":{},"us":[]}}"#, self.name(s)),
            T::Sort(l) => format!(r#""sort":{l}"#),
            T::App(f, x) => {
                let (f, x) = (self.term(f, scope), self.term(x, scope));
                format!(r#""app":{{"fn":{f},"arg":{x}}}"#)
            }
            T::Bind(kind, x, ty, body) => {
                let ty = self.term(ty, scope);
                let body = self.under(*x, body, scope);
                format!(r#""{kind}":{{"name":0,"binderInfo":"default","type":{ty},"body":{body}}}"#)
            }
            T::Let(x, ty, value, body) => {
                let (ty, value) = (self.term(ty, scope), self.term(value, scope));
                let body = self.under(*x, body, scope);
                format!(r#""letE":{{"name":0,"type":{ty},"value":{value},"body":{body},"nondep":false}}"#)
            }
        };
        self.row(what)
    }
    fn under(&mut self, x: Name, body: &T, scope: &mut Vec<Name>) -> usize {
        scope.push(x);
        let n = self.term(body, scope);
        scope.pop();
        n
    }

    fn axiom(&mut self, name: &str, ty: Term) {
        let ty = self.term(&ty, &mut Vec::new());
        let n = self.name(name);
        let _ = writeln!(self.text, r#"{{"axiom":{{"name":{n},"type":{ty},"levelParams":[],"isUnsafe":false}}}}"#);
    }
    fn define(&mut self, name: &str, ty: Term, value: Term) {
        let (ty, value) = (self.term(&ty, &mut Vec::new()), self.term(&value, &mut Vec::new()));
        let n = self.name(name);
        let _ = writeln!(
            self.text,
            r#"{{"def":{{"name":{n},"type":{ty},"value":{value},"all":[{n}],"hints":"abbrev","levelParams":[],"safety":"safe"}}}}"#
        );
    }
}

/// The same shape before with all orders of three variables, equal ones too: first copies for what comes.
fn start(rnd: &mut Python, shape: Shape, edges: &[i64]) -> Export {
    let mut e = Export {
        text: "{\"meta\":{\"format\":{\"version\":\"3.2.0\"}}}\n{\"il\":1,\"succ\":0}\n".to_string(),
        names: HashMap::new(),
        terms: HashMap::new(),
    };
    e.axiom("A", sort(1));
    e.axiom("g", pi(A_, a(), pi(B_, a(), a())));
    e.axiom("h", pi(A_, pi(B_, a(), a()), a()));
    e.axiom("P", pi(A_, a(), sort(0)));
    e.axiom("p", pi(A_, a(), app(c("P"), v(A_))));
    let mut warm: Vec<[usize; 3]> = (0..27).map(|i| [i / 9, i / 3 % 3, i % 3]).collect();
    rnd.shuffle(&mut warm);
    for (k, order) in warm.iter().enumerate() {
        let mut some = rnd.sample(edges, 3);
        some.sort();
        let t = shape(v(some[order[0]]), v(some[order[1]]), v(some[order[2]]));
        let n = some[2] + 1;
        e.define(&format!("warm{k}"), statement(n, &t), proof(n, &t, k % 2 == 1));
    }
    e
}

struct Case {
    label: String,
    text: String,
    good: bool,
}

fn cases(edges: &[i64], many: usize, each: usize, mut to: impl FnMut(Case)) {
    let mut rnd = Python::new(1);
    let of = |shape: Shape, w: &[i64]| shape(v(w[0]), v(w[1]), v(w[2]));
    for &(called, shape, count) in SHAPES {
        for applied in [false, true] {
            let label = format!("{called}{}", if applied { ", applied" } else { "" });
            let mut good = start(&mut rnd, shape, edges);
            let mut all = Vec::new();
            for &x in edges {
                for &y in edges {
                    for &z in edges {
                        all.push([x, y, z]);
                    }
                }
            }
            for (k, w) in rnd.sample(&all, many).iter().enumerate() {
                let (t, n) = (of(shape, w), w.iter().max().unwrap() + 1);
                good.define(&format!("good{k}"), statement(n, &t), proof(n, &t, applied));
            }
            to(Case { label: format!("{label}, many of them"), text: good.text, good: true });
            for _ in 0..each {
                let right = [rnd.choice(edges), rnd.choice(edges), rnd.choice(edges)];
                let mut n = right.iter().max().unwrap() + 1;
                let mut wrong;
                loop {
                    wrong = right;
                    let two = rnd.sample(&[0usize, 1, 2], 2);
                    let (x, y) = (two[0], two[1]);
                    match rnd.below(3) {
                        0 => wrong.swap(x, y),      // two change places
                        1 => wrong[x] = wrong[y],   // one is the same as another
                        _ => {
                            // one is its neighbour, or any other
                            let any = rnd.below(n as usize) as i64;
                            wrong[x] = rnd.choice(&[wrong[x] - 1, wrong[x] + 1, any]);
                        }
                    }
                    if (0..n).contains(&wrong[x]) && count.iter().any(|&q| wrong[q] != right[q]) {
                        break;
                    }
                    if n == 1 {
                        n = 2;
                    }
                }
                let mut bad = start(&mut rnd, shape, edges);
                bad.define("test", statement(n, &of(shape, &right)), proof(n, &of(shape, &wrong), applied));
                to(Case { label: format!("{label}, {right:?} against {wrong:?}"), text: bad.text, good: false });
            }
        }
    }
}
fn all_cases(mut to: impl FnMut(Case)) {
    cases(EDGES, 400, 25, &mut to);
    cases(FAR, 60, 10, &mut to);
}

/// The exit code, if there is one within two minutes, and what the program said.
fn run(program: &str, args: &[&str], env: &[(&str, &str)], file: &Path, said: &Path) -> (Option<i32>, String) {
    let out = File::create(said).expect("a temporary file");
    let mut cmd = Command::new(program);
    cmd.args(args).arg(file).stdin(Stdio::null()).stdout(out.try_clone().unwrap()).stderr(out);
    for (k, _) in std::env::vars().filter(|(k, _)| k.starts_with("PLU_")) {
        cmd.env_remove(k);
    }
    let mut child = cmd.envs(env.iter().copied()).spawn().unwrap_or_else(|e| panic!("{program}: {e}"));
    let end = Instant::now() + Duration::from_secs(120);
    let code = loop {
        match child.try_wait().expect("wait") {
            Some(s) => break s.code(),
            None if Instant::now() < end => std::thread::sleep(Duration::from_micros(300)),
            None => {
                let _ = child.kill();
                let _ = child.wait();
                break None;
            }
        }
    };
    (code, String::from_utf8_lossy(&fs::read(said).unwrap_or_default()).into_owned())
}

/// How many records the fast kernel gave up, with -v.
fn given_up(said: &str) -> Option<u64> {
    let line = said.lines().find(|l| l.starts_with("fast kernel: ") && l.contains(" given up"))?;
    line.split(", ").nth(1)?.split(' ').next()?.parse().ok()
}

fn check(case: &Case, binary: &str, oracle: Option<&str>, folder: &Path, thread: usize) -> (usize, usize) {
    let (file, said) = (folder.join(format!("{thread}.ndjson")), folder.join(format!("{thread}.txt")));
    fs::write(&file, &case.text).expect("a temporary file");
    let want = Some(if case.good { 0 } else { 1 });
    let (mut n, mut bad) = (0, 0);
    let mut one = |program: &str, args: &[&str], env: &[(&str, &str)], verbose: bool| {
        let (code, out) = run(program, args, env, &file, &said);
        n += 1;
        if code != want || (case.good && verbose && given_up(&out) != Some(0)) {
            bad += 1;
            let tail: String = out.chars().rev().take(400).collect::<Vec<_>>().into_iter().rev().collect();
            println!("WRONG {}: {program} {env:?} returned {code:?}\n{tail}", case.label);
        }
    };
    one(binary, &["-v", "-j", "1"], &[], true);
    one(binary, &["-j", "4"], &[("PLU_BOTH", "1")], false);
    one(binary, &["-v", "-j", "4"], &[("PLU_COLD", "2"), ("PLU_CHUNK", "3000")], true);
    if let Some(lean) = oracle {
        one(lean, &["--silent", "--from-export"], &[], false);
    }
    (n, bad)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() == 2 && args[0] == "--write" {
        let folder = PathBuf::from(&args[1]);
        let mut n = 0;
        all_cases(|case| {
            fs::write(folder.join(format!("{}-{n:04}.ndjson", if case.good { "good" } else { "bad" })), case.text).expect("write");
            n += 1;
        });
        println!("{n} files");
        return;
    }
    let Some(binary) = args.first() else {
        eprintln!("usage: copies BINARY [JOBS [LEANCHECKER]], or copies --write FOLDER");
        std::process::exit(2);
    };
    let jobs = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(2usize).max(1);
    let oracle = args.get(2).map(String::as_str);
    let folder = std::env::temp_dir().join(format!("copies-{}", std::process::id()));
    fs::create_dir(&folder).expect("a temporary folder");
    let (runs, wrong) = (AtomicUsize::new(0), AtomicUsize::new(0));
    let (give, take) = mpsc::sync_channel::<Case>(2 * jobs);
    let take = Mutex::new(take);
    std::thread::scope(|s| {
        for thread in 0..jobs {
            let (take, folder, runs, wrong) = (&take, &folder, &runs, &wrong);
            s.spawn(move || loop {
                let case = take.lock().unwrap().recv();
                let Ok(case) = case else { break };
                let (n, bad) = check(&case, binary, oracle, folder, thread);
                runs.fetch_add(n, Ordering::Relaxed);
                wrong.fetch_add(bad, Ordering::Relaxed);
            });
        }
        all_cases(|case| give.send(case).expect("a thread that takes it"));
        drop(give);
    });
    for thread in 0..jobs {
        let _ = fs::remove_file(folder.join(format!("{thread}.ndjson")));
        let _ = fs::remove_file(folder.join(format!("{thread}.txt")));
    }
    let _ = fs::remove_dir(&folder);
    let (n, bad) = (runs.into_inner(), wrong.into_inner());
    println!("{n} runs, {bad} wrong");
    std::process::exit((bad != 0) as i32);
}
