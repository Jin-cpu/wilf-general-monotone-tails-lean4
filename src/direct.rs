// Direct position-choice check, independent of the block decomposition.
// Compile with rustc --edition=2021 -O direct.rs -o direct[.exe]
// Usage: direct 0 3 12   (one prefix, tail length, maximum length)
//        direct 00,01 2 11   (a set of prefixes)  [optional flag list]
use std::collections::BTreeMap;
use std::env;
const LIM: usize = 30;

#[derive(Clone,Copy)]
struct Pending {
    choices: u32,  // all potentially usable values below a selected high subsequence
    need: usize,   // number of tail entries still to select
    dir: usize,    // 0 increasing, 1 decreasing
}
#[derive(Default)]
struct Tot {
    hit:[u128;2],
    first:[u128;2],
    second:[u128;2],
    hist:[BTreeMap<u64,u128>;2]
}
impl Tot {
    fn record(&mut self, count: [u64;2]){
        for (i,c) in count.into_iter().enumerate(){
            if c==0 {continue}
            self.hit[i]+=1;
            self.first[i]+=c as u128;
            self.second[i]+=(c as u128)*(c as u128);
            *self.hist[i].entry(c).or_insert(0)+=1;
        }
    }
}
struct Inputs {
    pats:Vec<Vec<u8>>, k:usize, n:usize, flag: Vec<usize>, min_low:usize,
}

// Try all high subsequences ending at this very position, working backwards.
// Compare the new coordinate with all coordinates already chosen. The use of
// an actual index, rather than a distinct value, counts repeated choices.
fn select(w:&[usize], p:&[u8], pos:usize, i:usize, a:&mut [usize;LIM], seen:u32,
          k:usize, min_low:usize, out:&mut Vec<Pending>) {
    let x=w[pos];
    if x<k+min_low || pos<i {return}
    for j in i+1..p.len(){
        if x.cmp(&a[j])!=p[i].cmp(&p[j]) {return}
    }
    a[i]=x;
    if i==0 {
        let b=*a[..p.len()].iter().min().unwrap();
        // Since the final high letter is >= b, an earlier value below b
        // cannot be used again in a 010-avoider.
        let choices=((1<<b)-1)& !seen;
        if (choices.count_ones() as usize)>=k {
            for dir in 0..2{out.push(Pending{choices,need:k,dir});}
        }
    } else {
        for z in (i-1)..pos { select(w,p,z,i-1,a,seen,k,min_low,out); }
    }
}

fn visit(inp:&Inputs, w:&mut [usize;LIM], j:usize, seen:u32, banned:u32,
         live:&[Pending], done:[u64;2], ans:&mut [Tot]){
    if j==inp.n{return}
    if live.is_empty() && done==[0,0] {
        if j+inp.k>=inp.n{return}
        // No future prefix can leave k unused smaller letters if the
        // largest possible high letter at the last viable position fails.
        let hi=inp.flag[inp.n-inp.k-1]-1;
        if ((((1u32<<hi)-1)& !seen).count_ones() as usize)<inp.k{return}
    }
    let mut next=Vec::<Pending>::with_capacity(if live.is_empty(){2}else{2*live.len()+2});
    let mut allowed=((1u32<<inp.flag[j])-1)& !banned;
    while allowed!=0 {
        let x=allowed.trailing_zeros() as usize;
        let bit=1u32<<x;
        allowed-=bit;
        w[j]=x;
        let new_seen=seen|bit;
        let ban=banned|(seen&(bit-1));
        let left=inp.n-j-1;
        let mut here=done;
        next.clear();
        for &t in live {
            let s=t.choices& !ban;
            if t.need<=left && (s.count_ones() as usize)>=t.need {
                next.push(Pending{choices:s,..t});  // skip
            }
            if t.choices&bit!=0 {
                if t.need==1 {
                    here[t.dir]+=1;
                } else {
                    let after=s & if t.dir==0 {!(bit|(bit-1))} else {bit-1};
                    if after.count_ones() as usize>=t.need-1{
                        next.push(Pending{choices:after,need:t.need-1,dir:t.dir});
                    }
                }
            }
        }
        if here!=[0,0]{ans[j+1].record(here);}
        if left==0 {continue}
        if left>=inp.k && x>=inp.k+inp.min_low &&
           (((bit-1)& !new_seen).count_ones() as usize)>=inp.k {
            let mut a=[0usize;LIM];
            for p in &inp.pats{
                select(&w[..j+1],p,j,p.len()-1,&mut a,new_seen,inp.k,inp.min_low,&mut next);
            }
        }
        if !next.is_empty() || here!=[0,0] || left>inp.k {
            visit(inp,w,j+1,new_seen,ban,&next,here,ans);
        }
    }
}

fn main(){
    let args:Vec<_>=env::args().collect();
    assert!(args.len()==4 || args.len()==5);
    let pats:Vec<Vec<u8>>=args[1].split(',').map(|s|s.bytes().map(|b|{assert!(b.is_ascii_digit());b-b'0'}).collect()).collect();
    assert!(pats.iter().all(|p|!p.is_empty() && p.len()<=LIM));
    let k:usize=args[2].parse().unwrap();
    let n:usize=args[3].parse().unwrap();
    let flag:Vec<usize>=if args.len()==4{(1..=n).collect()}else{args[4].split(',').map(|s|s.parse().unwrap()).collect()};
    assert!(n<=LIM && n>k && k>=2 && flag.len()==n);
    assert!(flag.iter().all(|&b|1<=b && b<=LIM) && flag.windows(2).all(|s|s[0]<=s[1]));
    let min_low=usize::from(flag[0]==1);
    let inp=Inputs{pats,k,n,flag,min_low};
    let mut rows:Vec<Tot>=(0..=n).map(|_|Tot::default()).collect();
    visit(&inp,&mut [0;LIM],0,0,0,&[],[0,0],&mut rows);
    println!("n\thitI\thitD\tfirstI\tfirstD\tsecondI\tsecondD\tgap0\tgap1\tgap2\thistDminusI");
    for (i,v) in rows.iter().enumerate(){
        let mut d=BTreeMap::<u64,i128>::new();
        for k in 0..2 {
            for (&c,&t) in &v.hist[k]{
                *d.entry(c).or_insert(0)+=if k==0{-(t as i128)}else{t as i128};
            }
        }
        let diff=|x:[u128;2]|(x[1] as i128)-(x[0] as i128);
        let msg=d.into_iter().filter(|&(_,c)|c!=0).map(|(a,b)|format!("{a}:{b}")).collect::<Vec<_>>().join(",");
        println!("{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",i,v.hit[0],v.hit[1],v.first[0],v.first[1],v.second[0],v.second[1],diff(v.hit),diff(v.first),diff(v.second),msg);
    }
}
