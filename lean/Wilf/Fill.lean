import Wilf.Shape
namespace Wilf.Tail
open List

variable {R : Rule} {a u v : Word} {x y : Nat} {f : Nat → Nat}

structure Supply (R : Rule) (a : Word) (f : Nat → Nat) : Prop where
  inj : ∀ i j, f i = f j → i = j
  fixed : ∀ i, ¬ Low R a i → f i = i
  low : ∀ i, Low R a i → Low R a (f i)

theorem Supply.extend (h : Supply R a f) (x : Nat) : Supply R (a ++ [x]) f := by
  refine ⟨h.inj,fun i hi => h.fixed _ (fun l => hi (l.mono (sublist_append_left _ _))),?_⟩
  intro i hi
  by_cases e : Low R a i
  · exact (h.low i e).mono (sublist_append_left _ _)
  · rwa [h.fixed _ e]

private def swap (x y z : Nat) := if z = x then y else if z = y then x else z

private theorem swap_inv (x y z : Nat) : swap x y (swap x y z) = z := by
  unfold swap
  split <;> split <;> simp_all <;> split <;> simp_all

private theorem swap_low (hx : Low R a x) (hy : Low R a y) (z : Nat)
    (hz : Low R a z) : Low R a (swap x y z) := by
  unfold swap
  split
  · exact hy
  · split <;> assumption

theorem Supply.exchange (s : Supply R a f) (hx : Low R a x) (hy : Low R a y) :
    Supply R a (fun z => swap x y (f z)) := by
  constructor
  · intro i j e
    apply s.inj
    simpa only [swap_inv] using congrArg (swap x y) e
  · intro i hi
    have ex := hx.lt hi
    have ey := hy.lt hi
    simp [s.fixed _ hi,swap,show i ≠ x by omega,show i ≠ y by omega]
  · exact fun i h => swap_low hx hy _ (s.low _ h)

private theorem pick (d : Bool) (a : Word) (R : Rule) (s : Word)
    (h : ∃ i ∈ s, Low R a i) :
    ∃ y ∈ s, Low R a y ∧ ∀ z ∈ s, Low R a z → Ord d y z := by
  induction s with
  | nil => simp at h
  | cons i t ih =>
    by_cases g : ∃ j ∈ t, Low R a j
    · obtain ⟨j,m,l,b⟩ := ih g
      by_cases e : Low R a i ∧ Ord d i j
      · refine ⟨i,by simp,e.1,?_⟩
        intro z hz lo
        rcases mem_cons.mp hz with rfl|hz
        · exact ord_refl _ _
        · exact ord_trans e.2 (b _ hz lo)
      · refine ⟨j,by simp [m],l,?_⟩
        intro z hz lo
        rcases mem_cons.mp hz with rfl|hz
        · exact (ord_total _ _ _).resolve_left (fun k => e ⟨lo,k⟩)
        · exact b _ hz lo
    · obtain ⟨j,m,l⟩ := h
      obtain rfl := (mem_cons.mp m).resolve_right (fun v => g ⟨j,v,l⟩)
      refine ⟨j,by simp,l,?_⟩
      intro z hz lo
      obtain rfl := (mem_cons.mp hz).resolve_right (fun v => g ⟨z,v,lo⟩)
      exact ord_refl _ _

private theorem same_swapped (hx : x ∈ u) (hy : y ∈ u) :
    Same (u.map (swap x y)) u := by
  have keep : ∀ z ∈ u, swap x y z ∈ u := by
    intro z m
    unfold swap
    split
    · assumption
    · split <;> assumption
  intro z
  constructor
  · intro h
    obtain ⟨i,m,rfl⟩ := mem_map.mp h
    exact keep i m
  · intro h
    exact mem_map.mpr ⟨_,keep z h,swap_inv _ _ _⟩

theorem fill (d : Bool) (R : Rule) (a u : Word) (f : Nat → Nat) (s : Supply R a f) :
    ∃ v, Shape R a u v ∧ Same (u.map f) v ∧ Legal R d a v := by
  induction u generalizing a f with
  | nil =>
    refine ⟨[],.nil,fun _ => Iff.rfl,?_⟩
    intro b i w h
    simp at h
  | cons x u ih =>
    by_cases hx : Low R a x
    · have mx : f x ∈ (x::u).map f := by simp
      obtain ⟨y,my,hy,hymin⟩ := pick d a R ((x::u).map f) ⟨_,mx,s.low _ hx⟩
      let g := fun z => swap (f x) y (f z)
      have sg : Supply R a g := s.exchange (s.low _ hx) hy
      have gx : g x = y := by simp [g,swap]
      obtain ⟨v,t,m,l⟩ := ih a g sg
      have all : Same ((x::u).map f) (y::v) := by
        have eq := same_swapped mx my
        intro z
        rw [← eq z, map_map]
        change z ∈ (x::u).map g ↔ _
        simp only [map_cons,gx,mem_cons,m z]
      have flag : x ∈ u ↔ y ∈ v := by
        rw [← m y]
        constructor
        · exact fun h => mem_map.mpr ⟨_,h,gx⟩
        · intro h
          obtain ⟨i,hi,e⟩ := mem_map.mp h
          exact (sg.inj _ _ (e.trans gx.symm)) ▸ hi
      refine ⟨y::v,.low hx hy flag t,all,(legal_low hy).mpr ⟨?_,l⟩⟩
      exact fun z hz => hymin z ((all z).mpr (mem_cons_of_mem _ hz))
    · obtain ⟨v,t,m,l⟩ := ih (a++[x]) f (s.extend x)
      have keep : ∀ z, ¬ Low R a z → (z ∈ u ↔ z ∈ v) := by
        intro z hz
        rw [← m z]
        constructor
        · exact fun h => mem_map.mpr ⟨_,h,s.fixed _ hz⟩
        · intro h
          obtain ⟨i,hi,e⟩ := mem_map.mp h
          exact (s.inj _ _ (e.trans (s.fixed z hz).symm)) ▸ hi
      refine ⟨x::v,.high hx keep t,?_,legal_cons.mpr ⟨fun h => (hx h).elim,l⟩⟩
      intro z
      simp only [map_cons,s.fixed _ hx,mem_cons,m z]

theorem compare (R : Rule) (d e : Bool) (n : Nat) :
    count n (Pat R d) ≤ count n (Pat R e) := by
  apply by_relation n (fun u v => Legal R d [] u ∧ Shape R [] u v ∧ Same u v)
  · rintro u ⟨len,b,c,p⟩
    have legal := legal_iff.mpr p
    obtain ⟨v,t,m,l⟩ := fill e R [] u id ⟨fun _ _ h => h,fun _ _ => rfl,fun _ h => h⟩
    exact ⟨v,⟨t.size.symm.trans len,t.bound (by simp) b,t.clean c legal l,legal_iff.mp l⟩,
      legal,t,by simpa using m⟩
  · rintro u w v ⟨lu,s,m⟩ ⟨lw,t,k⟩
    exact (s.trans t.symm).det (fun i => (m i).trans (k i).symm) lu lw

theorem swap_tails (R : Rule) : Equivalent (Pat R false) (Pat R true) :=
  fun n => Nat.le_antisymm (compare R _ _ n) (compare R _ _ n)

end Wilf.Tail

namespace Wilf
open Tail

def p2201 := Four fun a b c d => a = b ∧ c < d ∧ d < a
def p2210 := Four fun a b c d => a = b ∧ d < c ∧ c < a
def p2301 := Four fun a b c d => a < b ∧ c < d ∧ d < a
def p2310 := Four fun a b c d => a < b ∧ d < c ∧ c < a
def p3201 := Four fun a b c d => b < a ∧ c < d ∧ d < b
def p3210 := Four fun a b c d => b < a ∧ d < c ∧ c < b

theorem wilf2201 : Equivalent p2201 p2210 := by
  have e : p2201 = Pat (two (· = ·)) false := by
    unfold p2201
    rw [two_pat]
    congr 1
    funext a b c d
    apply propext
    simp only [Tail.Ord, Bool.false_eq_true, ite_false]
    omega
  have f : p2210 = Pat (two (· = ·)) true := by
    unfold p2210
    rw [two_pat]
    congr 1
    funext a b c d
    apply propext
    simp only [Tail.Ord, ite_true]
    omega
  rw [e,f]
  exact swap_tails _

theorem wilf2301 : Equivalent p2301 p2310 := by
  have e : p2301 = Pat (two (· < ·)) false := by
    unfold p2301
    rw [two_pat]
    congr 1
    funext a b c d
    apply propext
    simp only [Tail.Ord, Bool.false_eq_true, ite_false]
    omega
  have f : p2310 = Pat (two (· < ·)) true := by
    unfold p2310
    rw [two_pat]
    congr 1
    funext a b c d
    apply propext
    simp only [Tail.Ord, ite_true]
    omega
  rw [e,f]
  exact swap_tails _

theorem wilf3201 : Equivalent p3201 p3210 := by
  have e : p3201 = Pat (two (· > ·)) false := by
    unfold p3201
    rw [two_pat]
    congr 1
    funext a b c d
    apply propext
    simp only [Tail.Ord,gt_iff_lt, Bool.false_eq_true, ite_false]
    omega
  have f : p3210 = Pat (two (· > ·)) true := by
    unfold p3210
    rw [two_pat]
    congr 1
    funext a b c d
    apply propext
    simp only [Tail.Ord,gt_iff_lt, ite_true]
    omega
  rw [e,f]
  exact swap_tails _

#print axioms wilf2201
#print axioms wilf2301
#print axioms wilf3201
end Wilf
