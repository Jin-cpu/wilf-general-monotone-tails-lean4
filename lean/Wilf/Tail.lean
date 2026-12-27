import Wilf.Reflect
namespace Wilf
open List
namespace Tail
abbrev Rule := Property
variable {R : Rule} {a b u v w : Word} {x y z : Nat} {d : Bool}

/-- True means the eligible low entries have to be increasing. -/
def Ord (d : Bool) (x y : Nat) := if d then x ≤ y else y ≤ x

theorem ord_refl (d : Bool) (x : Nat) : Ord d x x := by simp [Ord]
theorem ord_total (d : Bool) (x y : Nat) : Ord d x y ∨ Ord d y x := by
  cases d <;> simp [Ord] <;> omega
theorem ord_anti (h : Ord d x y) (j : Ord d y x) : x = y := by
  cases d <;> simp [Ord] at * <;> omega
theorem ord_trans (h : Ord d x y) (j : Ord d y z) : Ord d x z := by
  cases d <;> simp [Ord] at * <;> omega

/-- A witness is any nonempty earlier pattern with every letter above the query. -/
def Low (R : Rule) (a : Word) (x : Nat) :=
  ∃ p, p <+ a ∧ p ≠ [] ∧ R p ∧ ∀ i ∈ p, x < i

theorem Low.mono (h : Low R a x) (s : a <+ b) : Low R b x := by
  obtain ⟨p,t,ne,r,f⟩ := h
  exact ⟨p,t.trans s,ne,r,f⟩

theorem Low.down (h : Low R a x) (l : y ≤ x) : Low R a y := by
  obtain ⟨p,t,ne,r,f⟩ := h
  exact ⟨p,t,ne,r,fun i m => Nat.lt_of_le_of_lt l (f i m)⟩

theorem Low.lt (h : Low R a x) (n : ¬ Low R a y) : x < y :=
  Nat.lt_of_not_ge (fun l => n (h.down l))

private theorem bypass (h : w <+ a ++ x :: b) (m : x ∉ w) : w <+ a ++ b := by
  obtain ⟨p,q,rfl,f,g⟩ := sublist_append_iff.mp h
  rcases sublist_cons_iff.mp g with t | ⟨r,rfl,_⟩
  · exact f.append t
  · simp at m

theorem Low.keep (h : Low R a x) :
    Low R (a ++ x :: b) y ↔ Low R (a ++ b) y := by
  refine ⟨?_,fun f => f.mono (Sublist.append (Sublist.refl a) ((Sublist.refl b).cons x))⟩
  rintro ⟨p,s,ne,r,f⟩
  by_cases e : y ≤ x
  · exact (h.down e).mono (sublist_append_left _ _)
  · exact ⟨p,bypass s (fun m => e (Nat.le_of_lt (f x m))),ne,r,f⟩

theorem high_append (hi : ¬ Low R a x) (le : y ≤ x) : ¬ Low R (a ++ [y]) x := by
  rintro ⟨p,s,ne,r,f⟩
  have t : p <+ a ++ [] := bypass (x := y) (b := []) s (fun m => Nat.not_lt.mpr le (f y m))
  exact hi ⟨p,by simpa using t,ne,r,f⟩

theorem low_bounded {k : Nat} (all : ∀ i ∈ a, i < k) (h : Low R a x) : x < k := by
  obtain ⟨p,t,ne,_,f⟩ := h
  cases p with
  | nil => contradiction
  | cons i p => exact Nat.lt_trans (f i (by simp)) (all i (t.subset (by simp)))

def Pat (R : Rule) (d : Bool) : Property := fun w =>
  ∃ p x y, w = p ++ [x,y] ∧ p ≠ [] ∧ R p ∧
    (∀ i ∈ p, x < i) ∧ (∀ i ∈ p, y < i) ∧ ¬ Ord d x y

def two (r : Nat → Nat → Prop) : Rule := fun w => ∃ i j, w = [i,j] ∧ r i j

theorem two_pat (r : Nat → Nat → Prop) (d : Bool) :
    Pat (two r) d = Four (fun i j x y =>
      r i j ∧ x < i ∧ x < j ∧ y < i ∧ y < j ∧ ¬ Ord d x y) := by
  funext w
  apply propext
  constructor
  · rintro ⟨_,x,y,rfl,_,⟨i,j,rfl,h⟩,f,g,e⟩
    exact ⟨i,j,x,y,rfl,h,f i (by simp),f j (by simp),g i (by simp),g j (by simp),e⟩
  · rintro ⟨i,j,x,y,rfl,h,f,g,l,k,e⟩
    exact ⟨[i,j],x,y,rfl,by simp,⟨i,j,rfl,h⟩,by simp [f,g],by simp [l,k],e⟩

def Legal (R : Rule) (d : Bool) (a w : Word) :=
  ∀ u x v, w = u ++ x :: v → Low R (a ++ u) x →
    ∀ y ∈ v, Low R (a ++ u) y → Ord d x y

theorem legal_cons :
    Legal R d a (x::w) ↔
    (Low R a x → ∀ y ∈ w, Low R a y → Ord d x y) ∧ Legal R d (a ++ [x]) w := by
  constructor
  · intro h
    constructor
    · simpa using h [] x w rfl
    · intro u z v eq
      simpa only [append_assoc,singleton_append] using h (x::u) z v (by simp [eq])
  · rintro ⟨f,g⟩ u z v eq
    cases u with
    | nil =>
      obtain ⟨rfl,rfl⟩ := cons.inj eq
      simpa
    | cons y u =>
      obtain ⟨rfl,e⟩ := cons.inj eq
      simpa only [append_assoc,singleton_append] using g u z v e

theorem legal_low (lo : Low R a x) :
    Legal R d a (x :: w) ↔ (∀ y ∈ w, Low R a y → Ord d x y) ∧ Legal R d a w := by
  rw [legal_cons]
  simp only [lo, true_implies, Legal,append_assoc, singleton_append, Low.keep lo]

theorem split_at {p : Word} (s : (p ++ x :: [y]) <+ w) :
    ∃ u v, w = u ++ x :: v ∧ p <+ u ∧ y ∈ v := by
  induction w generalizing p with
  | nil =>
    have h := s.length_le
    simp at h
  | cons a w ih =>
    rcases sublist_cons_iff.mp s with f|⟨r,e,g⟩
    · obtain ⟨u,v,rfl,h,m⟩ := ih f
      exact ⟨a::u,v,rfl,h.cons a,m⟩
    · cases p with
      | nil =>
        obtain ⟨rfl,rfl⟩ := cons.inj e
        exact ⟨[],w,rfl,Sublist.refl _,singleton_sublist.mp g⟩
      | cons b p =>
        obtain ⟨rfl,rfl⟩ := cons.inj e
        obtain ⟨u,v,rfl,h,m⟩ := ih g
        exact ⟨b::u,v,rfl,h.cons_cons _,m⟩

theorem legal_iff : Legal R d [] w ↔ Avoid (Pat R d) w := by
  constructor
  · rintro h _ s ⟨p,x,y,rfl,ne,r,f,g,diff⟩
    obtain ⟨u,v,e,t,m⟩ := split_at (p := p) (x := x) (y := y) s
    exact diff (h u x v e ⟨p,t,ne,r,f⟩ y m ⟨p,t,ne,r,g⟩)
  · rintro h u x v rfl ⟨p,t,np,r,f⟩ y m ⟨q,tq,nq,rq,g⟩
    by_cases b : Ord d x y
    · exact b
    exfalso
    have s := (singleton_sublist.mpr m).cons_cons x
    by_cases e : x ≤ y
    · exact h _ (tq.append s) ⟨q,x,y,rfl,nq,rq,fun i l => Nat.lt_of_le_of_lt e (g i l),g,b⟩
    · exact h _ (t.append s) ⟨p,x,y,rfl,np,r,f,fun i l => Nat.lt_trans (Nat.lt_of_not_ge e) (f i l),b⟩

end Tail
end Wilf
