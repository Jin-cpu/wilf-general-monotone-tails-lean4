import Wilf.Fill

/-! Two low letters for any high-subsequence predicate. The allowed set of
letters at position j need only contain all strict predecessors of every
letter allowed at an earlier position. The bound corollary permits a drop by
one from any earlier upper bound. Positions are numbered starting at 1. -/
namespace Wilf.Flag
open List Tail

abbrev Board := Nat → Nat → Prop

def Closed (B : Board) : Prop :=
  ∀ i j x y, i < j → B i x → y < x → B j y

def Fits (B : Board) : Nat → Word → Prop
  | _, [] => True
  | i, x::xs => B i x ∧ Fits B (i+1) xs

def Earlier (B : Board) (i : Nat) (a : Word) : Prop :=
  ∀ j, i ≤ j → ∀ x ∈ a, ∀ y, y < x → B j y

variable {B : Board} {R : Rule} {a u v w : Word} {i n : Nat} {d e : Bool}

theorem shape_fits (cl : Closed B) (s : Shape R a u v)
    (pre : Earlier B i a) (h : Fits B i u) : Fits B i v := by
  induction s generalizing i with
  | nil => trivial
  | @high a x u v hi keep t ih =>
    refine ⟨h.1, ih ?_ h.2⟩
    intro j l z m y hy
    simp at m
    rcases m with m|rfl
    · exact pre j (by omega) z m y hy
    · exact cl i j _ y l h.1 hy
  | @low a x y u v hx hy flag t ih =>
    refine ⟨?_,ih (fun j l => pre j (by omega)) h.2⟩
    obtain ⟨p,sub,ne,_,hpos⟩ := hy
    cases p with
    | nil => contradiction
    | cons z zs =>
      exact pre i (Nat.le_refl _) z (sub.subset (by simp)) y (hpos z (by simp))

def Admissible (B : Board) (n : Nat) (R : Rule) (d : Bool) (u : Word) : Prop :=
  u.length = n ∧ Fits B 1 u ∧ Clean u ∧ Avoid (Pat R d) u

def Mates (R : Rule) (u v : Word) := Shape R [] u v ∧ Same u v

theorem Mates.symm (r : Mates R u v) : Mates R v u :=
  ⟨r.1.symm, fun z => (r.2 z).symm⟩

theorem unique_mate (r : Mates R u v) (s : Mates R u w)
    (vok : Avoid (Pat R e) v) (wok : Avoid (Pat R e) w) : v = w :=
  (r.1.symm.trans s.1).det (fun z => (r.2 z).symm.trans (s.2 z))
    (legal_iff.mpr vok) (legal_iff.mpr wok)

/-- For either orientation there is a unique admissible mate. The same
symmetric relation gives the inverse on the opposite avoidance class. -/
theorem pair (cl : Closed B) (h : Admissible B n R d u) (e : Bool) :
    ∃ v, Admissible B n R e v ∧ Mates R u v ∧
      ∀ w, Admissible B n R e w → Mates R u w → w = v := by
  obtain ⟨l,b,c,p⟩ := h
  obtain ⟨v,t,m,f⟩ := fill e R [] u id ⟨fun _ _ h => h,fun _ _ => rfl,fun _ h => h⟩
  have r : Mates R u v := ⟨t, by simpa using m⟩
  have g := legal_iff.mp f
  refine ⟨v,⟨t.size.symm.trans l,shape_fits cl t ?_ b,
    t.clean c (legal_iff.mpr p) f,g⟩,r,?_⟩
  · simp [Earlier]
  · intro w h s
    exact unique_mate s r h.2.2.2 g

/-- A list of all words subject to a sequence of strict bounds. -/
def boxWords (b : Nat → Nat) : Nat → Nat → List Word
  | _, 0 => [[]]
  | i, n+1 => (range (b i)).flatMap (fun z => (boxWords b (i+1) n).map (z :: ·))

def board (b : Nat → Nat) : Board := fun i x => x < b i

theorem boxWords_spec {b : Nat → Nat} :
    u ∈ boxWords b i n ↔ u.length = n ∧ Fits (board b) i u := by
  induction n generalizing i u with
  | zero => cases u <;> simp [boxWords, Fits]
  | succ n ih =>
    cases u with
    | nil => simp [boxWords]
    | cons x xs =>
      simp [boxWords, mem_flatMap, mem_map, ih, Fits, board, and_assoc, and_left_comm, and_comm]

open scoped Classical in
private noncomputable def select (P : Property) : List Word → List Word
  | [] => []
  | x :: xs => if P x ∧ x ∉ select P xs then x :: select P xs else select P xs

private theorem select_spec (P : Property) (xs : List Word) :
    (select P xs).Nodup ∧ ∀ x, x ∈ select P xs ↔ P x ∧ x ∈ xs := by
  induction xs with
  | nil => simp [select]
  | cons a xs ih =>
    rw [select]
    split
    · rename_i h
      refine ⟨nodup_cons.mpr ⟨h.2,ih.1⟩,?_⟩
      intro x
      rw [mem_cons, mem_cons, ih.2]
      by_cases e : x = a
      · simp [e,h.1]
      · simp [e]
    · rename_i h
      refine ⟨ih.1,?_⟩
      intro x
      rw [ih.2, mem_cons]
      by_cases e : x = a
      · subst x
        by_cases g : P a
        · have m : a ∈ select P xs := Classical.byContradiction (fun n => h ⟨g,n⟩)
          simp [g,((ih.2 _).mp m).2]
        · simp [g]
      · simp [e]

noncomputable def catalogue (b : Nat → Nat) (n : Nat) (R : Rule) (d : Bool) :=
  select (Admissible (board b) n R d) (boxWords b 1 n)

noncomputable def count (b : Nat → Nat) (n : Nat) (R : Rule) (d : Bool) :=
  (catalogue b n R d).length

theorem catalogue_spec {b : Nat → Nat} :
    u ∈ catalogue b n R d ↔ Admissible (board b) n R d u := by
  unfold catalogue
  rw [(select_spec _ _).2, boxWords_spec]
  exact ⟨fun h => h.1, fun h => ⟨h,h.1,h.2.1⟩⟩

theorem catalogue_distinct (b n R d) : (catalogue b n R d).Nodup :=
  (select_spec _ _).1

private theorem injective_list {L : List Word} (nd : L.Nodup)
    (f : Word → Word) (one : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha,h⟩ := nodup_cons.mp nd
    rw [map_cons, nodup_cons]
    refine ⟨?_,ih h (fun x hx y hy => one x (by simp [hx]) y (by simp [hy]))⟩
    intro m
    obtain ⟨x,hx,eq⟩ := mem_map.mp m
    exact ha (one x (by simp [hx]) a (by simp) eq ▸ hx)

theorem compare {b : Nat → Nat} (cl : Closed (board b)) (n : Nat) (R : Rule) (d e : Bool) :
    count b n R d ≤ count b n R e := by
  classical
  let f (x : Word) := if h : Admissible (board b) n R d x then
      Classical.choose (pair cl h e) else []
  have spec (x : Word) (hx : x ∈ catalogue b n R d) :
      Admissible (board b) n R e (f x) ∧ Mates R x (f x) := by
    have h := catalogue_spec.mp hx
    simp only [f, dite_eq_left h]
    exact ⟨(Classical.choose_spec (pair cl h e)).1,(Classical.choose_spec (pair cl h e)).2.1⟩
  have sub : (catalogue b n R d).map f ⊆ catalogue b n R e := by
    intro v m
    obtain ⟨x,hx,rfl⟩ := mem_map.mp m
    exact catalogue_spec.mpr (spec _ hx).1
  have nd := injective_list (catalogue_distinct b n R d) f (by
    intro x hx y hy eq
    have m := (spec x hx).2.symm
    rw [eq] at m
    exact unique_mate m (spec y hy).2.symm (catalogue_spec.mp hx).2.2.2
      (catalogue_spec.mp hy).2.2.2)
  simpa only [count,length_map] using nd.length_le_of_subset sub

theorem swap {b : Nat → Nat} (hb : ∀ i j, i < j → b i ≤ b j + 1)
    (n : Nat) (R : Rule) : count b n R false = count b n R true := by
  have cl : Closed (board b) := by
    intro i j x y ij ok lt
    unfold board at *
    have := hb i j ij
    omega
  exact Nat.le_antisymm (compare cl n R false true) (compare cl n R true false)

theorem swap_monotone {b : Nat → Nat} (hb : ∀ i j, i ≤ j → b i ≤ b j)
    (n : Nat) (R : Rule) : count b n R false = count b n R true :=
  swap (fun i j h => Nat.le_succ_of_le (hb i j (Nat.le_of_lt h))) n R

end Wilf.Flag
