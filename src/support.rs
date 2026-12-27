// Exact binomial basis via insertions in a full marked occurrence.
// This check uses neither the threshold decomposition nor high witnesses.
// Input lines: prefix tail_length max_offset. Output one sparse row per layer.
use std::io::{self,BufRead};
use std::collections::{HashMap,BTreeMap};

fn place(w:&[u8], d:usize, left:usize, missing:u32, seen:u32, ban:u32,
         word:u128, out:&mut HashMap<u128,u32>){
    if w.is_empty() && left==0 {assert!(missing==0);*out.entry(word).or_default()+=1;return}
    if let Some((&x,tail))=w.split_first(){
        let m=1u32<<x;
        if ban&m==0{
            place(tail,d,left,missing,seen|m,ban|((m-1)&seen),word*16+x as u128,out);
        }
    }
    if left>0{
        let candidates=if missing.count_ones() as usize==left{missing}else{(1<<d)-1};
        let mut choices=candidates & !ban;
        while choices!=0{
            let x=choices.trailing_zeros();
            let m=1u32<<x;
            choices^=m;
            place(w,d,left-1,missing& !m,seen|m,ban|((m-1)&seen),word*16+x as u128,out);
        }
    }
}
fn histogram(p:&[u8], d:usize, extra:usize, slots:usize, sign:i64,
             hist:&mut BTreeMap<u32,i64>){
    let mut words=HashMap::<u128,u32>::new();
    for missing in 0u32..(1u32<<d){
        if missing.count_ones() as usize!=extra{continue}
        let levels:Vec<u8>=(0..d).filter(|&x|missing&(1<<x)==0).map(|x|x as u8).collect();
        let w:Vec<u8>=p.iter().map(|&x|levels[x as usize]).collect();
        place(&w,d,slots,missing,0,0,0,&mut words);
    }
    for c in words.into_values(){*hist.entry(c).or_default()+=sign;}
}
fn main(){
    for line in io::stdin().lock().lines(){
        let line=line.unwrap();
        let a:Vec<_>=line.split_whitespace().collect();
        if a.is_empty(){continue}
        let k:u8=a[1].parse().unwrap();
        let bound:usize=a[2].parse().unwrap();
        let high:Vec<u8>=a[0].bytes().map(|b|{assert!(b.is_ascii_digit());b-b'0'+k}).collect();
        let mut asc=high.clone();asc.extend(0..k);
        let mut desc=high.clone();desc.extend((0..k).rev());
        assert!(asc.len()+bound<=16 && k>=2);
        let d0=1+*high.iter().max().unwrap() as usize;
        for slots in 0..=bound{
            for extra in 0..=slots{
                let mut hist=BTreeMap::new();
                let d=d0+extra;
                histogram(&asc,d,extra,slots,-1,&mut hist);
                histogram(&desc,d,extra,slots,1,&mut hist);
                let text=hist.iter().filter(|(_,v)|**v!=0).map(|(j,c)|format!("{j}:{c}")).collect::<Vec<_>>().join(",");
                println!("{}\t{k}\t{slots}\t{extra}\t{text}",a[0]);
            }
        }
    }
}
