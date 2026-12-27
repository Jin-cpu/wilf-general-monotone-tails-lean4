import Wilf.Basic

namespace Wilf
open List

def Apart (a b : Word) := ∀ x ∈ a, x ∉ b
def LocalEnds (p : Property) := ∀ a b : Word,
    a ≠ [] → b ≠ [] → p (a ++ b) → ∃ x, x ∈ a ∧ x ∈ b

def ClosedWord (w : Word) := ∃ x a b, w = x :: a ∧ w = b ++ [x]

theorem local_of_closed {p : Property} (h : ∀ w, p w → ClosedWord w) : LocalEnds p := by
  intro a b ha hb hp
  obtain ⟨x,u,v,e,d⟩ := h _ hp
  have first : ∀ (s t : Word) (r : Word), s ≠ [] → s ++ t = x :: r → x ∈ s := by
    intro s t r hs he
    cases s with
    | nil => contradiction
    | cons z zs =>
      have m := (cons.inj he).1
      simp [m]
  exact ⟨x, first _ _ _ ha e, mem_reverse.mp (first b.reverse a.reverse v.reverse
    (by simpa using hb) (by simpa using congrArg List.reverse d))⟩

theorem avoid_append {a b : Word} {p : Property} (ends : LocalEnds p) (dis : Apart a b) :
    Avoid p (a ++ b) ↔ Avoid p a ∧ Avoid p b := by
  constructor
  · intro h
    exact ⟨fun u s => h u (s.trans (sublist_append_left _ _)),
      fun u s => h u (s.trans (sublist_append_right _ _))⟩
  · rintro ⟨l,r⟩ u s hu
    obtain ⟨c,d,rfl,hc,hd⟩ := sublist_append_iff.mp s
    by_cases x : c = []
    · exact r d hd (by simpa [x] using hu)
    by_cases y : d = []
    · exact l c hc (by simpa [y] using hu)
    obtain ⟨z,i,j⟩ := ends c d x y hu
    exact dis z (hc.subset i) (hd.subset j)

def P010 : Property := fun w => ∃ x y, w = [x,y,x] ∧ x < y

theorem clean_iff {w : Word} : Clean w ↔ Avoid P010 w := by
  constructor
  · rintro h _ s ⟨x,y,rfl,p⟩
    exact h x y p s
  · exact fun h x y p s => h _ s ⟨x,y,rfl,p⟩

theorem clean_append {u v : Word} (h : Apart u v) :
    Clean (u ++ v) ↔ Clean u ∧ Clean v := by
  simp only [clean_iff]
  apply avoid_append _ h
  apply local_of_closed
  rintro _ ⟨x,y,rfl,_⟩
  exact ⟨x,[y,x],[x,y],rfl,rfl⟩

theorem clean_reverse {w : Word} (h : Clean w) : Clean w.reverse := by
  intro x y e s
  exact h x y e (by simpa using s.reverse)

theorem Clean.sub {w u : Word} (h : Clean w) (s : u <+ w) : Clean u :=
  fun x y e f => h x y e (f.trans s)

/-- The block goes from its first letter to the last occurrence of that letter. -/
def Block (x : Nat) (b r : Word) :=
  (∃ s, b = x :: s) ∧ (∃ t, b = t ++ [x]) ∧ x ∉ r

private theorem take_block (x : Nat) (w : Word) : ∃ b r, x :: w = b ++ r ∧ Block x b r := by
  by_cases h : x ∈ w
  · obtain ⟨p,r,hp,hr⟩ : ∃ p r, w = p ++ x :: r ∧ x ∉ r := by
      induction w with
      | nil => simp at h
      | cons y ys ih =>
        by_cases hx : x ∈ ys
        · obtain ⟨p,r,e,u⟩ := ih hx
          exact ⟨y::p,r,by rw [e]; rfl,u⟩
        · have e : x = y := (mem_cons.mp h).resolve_right hx
          exact ⟨[],ys,by simp [e],hx⟩
    exact ⟨(x::p) ++ [x], r, by simp [hp], ⟨_,rfl⟩,⟨_,rfl⟩,hr⟩
  · exact ⟨[x],w,rfl,⟨[],rfl⟩,⟨[],rfl⟩,h⟩

private theorem block_unique {x y : Nat} {a b r s : Word}
    (ha : Block x a r) (hb : Block y b s) (eq : a ++ r = b ++ s) : a = b ∧ r = s := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,hr⟩ := ha
  obtain ⟨⟨w,hw⟩,⟨t,ht⟩,hs⟩ := hb
  have ex : x = y := (cons.inj (show x :: (u++r) = y :: (w++s) by rw [hu,hw] at eq; exact eq)).1
  subst y
  rw [hv,ht,append_assoc,append_assoc] at eq
  rcases append_eq_append_iff.mp eq with ⟨d,hd,ed⟩|⟨d,hd,ed⟩
  · cases d with
    | nil => simp at hd ed; exact ⟨by rw [hv,ht,hd],ed⟩
    | cons z zs =>
      have e : r = zs ++ [x] ++ s := by rw [append_assoc]; exact (cons.inj ed).2
      exact False.elim (hr (by simp [e]))
  · cases d with
    | nil => simp at hd ed; exact ⟨by rw [hv,ht,hd],ed.symm⟩
    | cons z zs =>
      have e : s = zs ++ [x] ++ r := by rw [append_assoc]; exact (cons.inj ed).2
      exact False.elim (hs (by simp [e]))

theorem block_facts {x : Nat} {b r : Word} (bl : Block x b r)
    (h : Clean (b++r)) : (∀ z ∈ b, z ≤ x) ∧ Apart b r := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,hr⟩ := bl
  have bound : ∀ z ∈ b, z ≤ x := by
    intro z m
    by_cases e : z ≤ x
    · exact e
    have lt : x < z := by omega
    have mid : [x,z,x] <+ b := by
      cases u with
      | nil => simp [hu] at m; omega
      | cons y ys =>
        cases v with
        | nil => simp [hv] at m; omega
        | cons t ts =>
          have eq : y :: ys = ts ++ [x] := (cons.inj (hu.symm.trans hv)).2
          rw [hu,eq] at m ⊢
          have mz : z ∈ ts := by simp at m; rcases m with e|e|e <;> first | omega | assumption
          exact ((singleton_sublist.mpr mz).append_right [x]).cons_cons x
    exact False.elim (h x z lt (mid.trans (sublist_append_left _ _)))
  refine ⟨bound, ?_⟩
  intro z m n
  have lt : z < x := Nat.lt_of_le_of_ne (bound z m) (by rintro rfl; contradiction)
  have mz : z ∈ v := by rw [hv] at m; simp at m; exact m.resolve_right (by omega)
  apply h z x lt
  rw [hv]
  exact ((singleton_sublist.mpr mz).append_right [x]).append (singleton_sublist.mpr n)

inductive Flip : Word → Word → Prop where
  | nil : Flip [] []
  | next {x : Nat} {a r s : Word} (h : Block x a r) (tail : Flip r s) :
      Flip (a ++ r) (a.reverse ++ s)

theorem Flip.mem {a b : Word} (f : Flip a b) (x : Nat) : x ∈ a ↔ x ∈ b := by
  induction f with
  | nil => rfl
  | next _ _ ih => simp only [mem_append,mem_reverse,ih]

theorem Flip.symm {a b : Word} (f : Flip a b) : Flip b a := by
  induction f with
  | nil => exact .nil
  | @next x a r s h g ih =>
    obtain ⟨⟨u,e⟩,⟨v,d⟩,n⟩ := h
    have t : Block x a.reverse s :=
      ⟨⟨v.reverse,by simp [d]⟩,⟨u.reverse,by simp [e]⟩, fun m => n ((g.mem x).mpr m)⟩
    simpa using Flip.next t ih

theorem Flip.unique {a b : Word} (f : Flip a b) :
    ∀ c, Flip a c → b = c := by
  suffices ∀ d c, Flip d c → a = d → b = c from fun c g => this _ c g rfl
  induction f with
  | nil =>
    rintro d c g eq
    cases g with
    | nil => rfl
    | next h _ => obtain ⟨u,e⟩ := h.1; simp [e] at eq
  | @next x a r s h _ ih =>
    rintro d c g eq
    cases g with
    | nil => obtain ⟨u,e⟩ := h.1; simp [e] at eq
    | next j k =>
      obtain ⟨rfl,rfl⟩ := block_unique h j eq
      rw [ih _ _ k rfl]

theorem flip_exists {p q : Property} (hp : LocalEnds p) (hq : LocalEnds q)
    (rev : ∀ w, p w ↔ q w.reverse) (k : Nat) (w : Word)
    (bw : Bounded k w) (cw : Clean w) (aw : Avoid p w) :
    ∃ v, Flip w v ∧ v.length = w.length ∧ Bounded k v ∧ Clean v ∧ Avoid q v := by
  match w with
  | [] =>
    exact ⟨[],.nil,rfl,bw,cw,fun u s h => aw u.reverse (by simpa using s.reverse)
      ((rev _).mpr (by simpa))⟩
  | x :: t =>
    have hx := bw.1
    obtain ⟨a,r,e,bl⟩ := take_block x t
    rw [e] at bw cw aw
    obtain ⟨upper,dis⟩ := block_facts bl cw
    obtain ⟨ca,cr⟩ := (clean_append dis).mp cw
    obtain ⟨ha,hr⟩ := (avoid_append hp dis).mp aw
    have br := ((bounded_append _ _ _).mp bw).2
    obtain ⟨s,rel,len,bs,cs,hs⟩ := flip_exists hp hq rev _ r br cr hr
    have sep : Apart a.reverse s := fun z m n => dis z (mem_reverse.mp m) ((rel.mem z).mpr n)
    rw [e]
    refine ⟨a.reverse ++ s, Flip.next bl rel, by simp [len], ?_,
      (clean_append sep).mpr ⟨clean_reverse ca,cs⟩, (avoid_append hq sep).mpr ⟨?_,hs⟩⟩
    · apply (bounded_append _ _ _).mpr
      exact ⟨bounded_all (fun z m => Nat.lt_of_le_of_lt (upper z (mem_reverse.mp m)) hx),
        by simpa using bs⟩
    · intro u su qu
      exact ha u.reverse (sublist_reverse_iff.mp su) ((rev _).mpr (by simpa))
termination_by w.length
decreasing_by
  obtain ⟨u,hu⟩ := bl.1
  rw [e,hu]
  simp
  omega

private theorem reflection_le {p q : Property} (hp : LocalEnds p) (hq : LocalEnds q)
    (rev : ∀ w, p w ↔ q w.reverse) (n : Nat) : count n p ≤ count n q := by
  apply by_relation n Flip
  · rintro w ⟨len,b,c,a⟩
    obtain ⟨v,f,l,bv,cv,av⟩ := flip_exists hp hq rev 1 w b c a
    exact ⟨v,⟨l.trans len,bv,cv,av⟩,f⟩
  · exact fun _ _ _ f g => f.symm.unique _ g.symm

/-- Any family of forbidden words whose endpoints agree may be reversed. -/
theorem reflection (p : Property) (h : ∀ w, p w → ClosedWord w) :
    Equivalent p (fun w => p w.reverse) := by
  have hp := local_of_closed h
  have hq : LocalEnds (fun w => p w.reverse) := by
    apply local_of_closed
    intro w m
    obtain ⟨x,a,b,e,d⟩ := h w.reverse m
    exact ⟨x,b.reverse,a.reverse,by simpa using congrArg List.reverse d,
      by simpa using congrArg List.reverse e⟩
  exact fun n => Nat.le_antisymm (reflection_le hp hq (by simp) n)
    (reflection_le hq hp (fun _ => Iff.rfl) n)

def p1101 := Four fun a b c d => a = b ∧ a = d ∧ c < a
def p1011 := Four fun a b c d => a = c ∧ a = d ∧ b < a
def p2012 := Four fun a b c d => a = d ∧ b < c ∧ c < a
def p2102 := Four fun a b c d => a = d ∧ c < b ∧ b < a

theorem wilf1101 : Equivalent p1101 p1011 := by
  have eq : p1011 = fun w => p1101 w.reverse := by
    funext w
    apply propext
    constructor
    · rintro ⟨a,b,c,d,rfl,rfl,rfl,h⟩
      exact ⟨a,a,b,a,rfl,rfl,rfl,h⟩
    · rintro ⟨a,b,c,d,e,rfl,rfl,h⟩
      exact ⟨a,c,a,a,by simpa using congrArg List.reverse e,rfl,rfl,h⟩
  rw [eq]
  apply reflection
  rintro _ ⟨a,b,c,d,rfl,_,rfl,_⟩
  exact ⟨a,_,[a,b,c],rfl,rfl⟩

theorem wilf2012 : Equivalent p2012 p2102 := by
  have eq : p2102 = fun w => p2012 w.reverse := by
    funext w
    apply propext
    constructor
    · rintro ⟨a,b,c,d,rfl,rfl,h,k⟩
      exact ⟨a,c,b,a,rfl,rfl,h,k⟩
    · rintro ⟨a,b,c,d,e,rfl,h,k⟩
      exact ⟨a,c,b,a,by simpa using congrArg List.reverse e,rfl,h,k⟩
  rw [eq]
  apply reflection
  rintro _ ⟨a,b,c,d,rfl,rfl,_⟩
  exact ⟨a,_,[a,b,c],rfl,rfl⟩

#print axioms wilf1101
#print axioms wilf2012
end Wilf
