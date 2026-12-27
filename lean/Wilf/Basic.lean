import Init

/-! Classical subsequence patterns and exact finite cardinalities, with no Mathlib. -/
namespace Wilf
open List
abbrev Word := List Nat
abbrev Property := Word → Prop

/-- The first available index is k (one-based in the final count). -/
def Bounded : Nat → Word → Prop
  | _, [] => True
  | k, x :: xs => x < k ∧ Bounded (k+1) xs

theorem bounded_append (k : Nat) (u v : Word) :
    Bounded k (u ++ v) ↔ Bounded k u ∧ Bounded (k+u.length) v := by
  induction u generalizing k with
  | nil => simp [Bounded]
  | cons x u ih =>
    simp only [cons_append, Bounded, ih, length_cons, and_assoc]
    rw [show k + 1 + u.length = k + (u.length + 1) by omega]

theorem bounded_all {u : Word} {k : Nat} (h : ∀ x ∈ u, x < k) : Bounded k u := by
  induction u generalizing k with
  | nil => trivial
  | cons a u ih =>
    exact ⟨h a (by simp), ih (fun x m => Nat.lt_succ_of_lt (h x (by simp [m])))⟩

def Clean (w : Word) := ∀ x y : Nat, x < y → ¬ [x,y,x] <+ w

def Avoid (pattern : Property) (w : Word) := ∀ u, u <+ w → ¬ pattern u

def Four (r : Nat → Nat → Nat → Nat → Prop) : Property :=
  fun w => ∃ a b c d, w = [a,b,c,d] ∧ r a b c d

theorem avoid_four {r : Nat → Nat → Nat → Nat → Prop} {w : Word} :
    Avoid (Four r) w ↔ ∀ a b c d, r a b c d → ¬ [a,b,c,d] <+ w := by
  constructor
  · exact fun h a b c d p s => h _ s ⟨a,b,c,d,rfl,p⟩
  · rintro h _ s ⟨a,b,c,d,rfl,p⟩
    exact h a b c d p s

def Class (n : Nat) (p : Property) (w : Word) :=
  w.length = n ∧ Bounded 1 w ∧ Clean w ∧ Avoid p w

def allWords : Nat → Nat → List Word
  | _, 0 => [[]]
  | k, n+1 => (range k).flatMap (fun x => (allWords (k+1) n).map (x :: ·))

theorem allWords_iff {w : Word} {k n : Nat} :
    w ∈ allWords k n ↔ w.length = n ∧ Bounded k w := by
  induction n generalizing k w with
  | zero => cases w <;> simp [allWords, Bounded]
  | succ n ih =>
    cases w with
    | nil => simp [allWords]
    | cons x xs =>
      simp [allWords, mem_flatMap, mem_map, ih, Bounded, and_assoc, and_left_comm, and_comm]

private def unique : List Word → List Word
  | [] => []
  | x :: xs => if x ∈ unique xs then unique xs else x :: unique xs

private theorem unique_spec (xs : List Word) :
    (unique xs).Nodup ∧ ∀ x, x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons a xs ih =>
    rw [unique]
    split
    · rename_i m
      refine ⟨ih.1, fun x => ?_⟩
      rw [mem_cons, ih.2]
      exact ⟨.inr, fun h => h.elim (fun e => e.symm ▸ (ih.2 a).mp m) id⟩
    · rename_i m
      exact ⟨nodup_cons.mpr ⟨m, ih.1⟩, fun x => by simp only [mem_cons, ih.2]⟩

open scoped Classical in
noncomputable def members (n : Nat) (p : Property) :=
  unique ((allWords 1 n).filter (fun w => decide (Class n p w)))

theorem mem_members {n : Nat} {p : Property} {w : Word} :
    w ∈ members n p ↔ Class n p w := by
  classical
  unfold members
  rw [(unique_spec _).2, mem_filter, decide_eq_true_eq, allWords_iff]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1,h.2.1⟩,h⟩⟩

theorem members_nodup (n : Nat) (p : Property) : (members n p).Nodup :=
  (unique_spec _).1

noncomputable def count (n : Nat) (p : Property) := (members n p).length
def Equivalent (p q : Property) := ∀ n, count n p = count n q

private theorem image_nodup {xs : List Word} (nd : xs.Nodup)
    (f g : Word → Word) (left : ∀ x ∈ xs, g (f x) = x) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [map_cons, nodup_cons]
    obtain ⟨ha,h⟩ := nodup_cons.mp nd
    refine ⟨?_,ih h (fun x m => left x (mem_cons_of_mem _ m))⟩
    intro m
    obtain ⟨x,hx,e⟩ := mem_map.mp m
    have eq := left x (mem_cons_of_mem _ hx)
    rw [e, left a (by simp)] at eq
    exact ha (eq.symm ▸ hx)

theorem injection {p q : Property} (n : Nat) (f g : Word → Word)
    (h : ∀ w, Class n p w → Class n q (f w) ∧ g (f w) = w) :
    count n p ≤ count n q := by
  have nd : (members n p).Nodup := (unique_spec _).1
  have sub : (members n p).map f ⊆ members n q := by
    intro y m
    obtain ⟨x,hx,rfl⟩ := mem_map.mp m
    exact mem_members.mpr (h x (mem_members.mp hx)).1
  have i := image_nodup nd f g (fun x m => (h x (mem_members.mp m)).2)
  simpa only [count,length_map] using i.length_le_of_subset sub

/-- A symmetric witness relation may be easier to use than a recursive function. -/
theorem by_relation {p q : Property} (n : Nat) (R : Word → Word → Prop)
    (total : ∀ w, Class n p w → ∃ v, Class n q v ∧ R w v)
    (uniqueLeft : ∀ w u v, R w v → R u v → w = u) :
    count n p ≤ count n q := by
  classical
  let f : Word → Word := fun w =>
    if h : Class n p w then Classical.choose (total w h) else []
  let g : Word → Word := fun v =>
    if h : ∃ w, R w v then Classical.choose h else []
  apply injection n f g
  intro w hw
  have spec : Class n q (f w) ∧ R w (f w) := by
    simp only [f, dite_eq_left hw]
    exact Classical.choose_spec (total w hw)
  refine ⟨spec.1,uniqueLeft _ _ (f w) ?_ spec.2⟩
  have ex : ∃ x, R x (f w) := ⟨w,spec.2⟩
  simp only [g, dite_eq_left ex]
  exact Classical.choose_spec ex

end Wilf
