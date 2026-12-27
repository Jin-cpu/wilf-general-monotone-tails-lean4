import Wilf.Tail

namespace Wilf.Tail
open List
variable {R : Rule} {a b u v w : Word} {x y z : Nat} {d : Bool}

/-- The unmarked subsequence, hole positions and repeat flags are fixed. -/
inductive Shape (R : Rule) : Word → Word → Word → Prop where
  | nil {a : Word} : Shape R a [] []
  | high {a : Word} {x : Nat} {u v : Word} (h : ¬ Low R a x)
      (keep : ∀ z, ¬ Low R a z → (z ∈ u ↔ z ∈ v)) (t : Shape R (a ++ [x]) u v) :
      Shape R a (x::u) (x::v)
  | low {a : Word} {x y : Nat} {u v : Word} (hx : Low R a x) (hy : Low R a y)
      (flag : x ∈ u ↔ y ∈ v) (t : Shape R a u v) :
      Shape R a (x::u) (y::v)

theorem Shape.symm (s : Shape R a u v) : Shape R a v u := by
  induction s with
  | nil => exact .nil
  | high h e _ ih => exact .high h (fun z m => (e z m).symm) ih
  | low h k e _ ih => exact .low k h e.symm ih

theorem Shape.trans (s : Shape R a u v) (t : Shape R a v w) : Shape R a u w := by
  induction s generalizing w with
  | nil => cases t; exact .nil
  | high h e _ ih =>
    cases t with
    | high _ f r => exact .high h (fun z m => (e z m).trans (f z m)) (ih r)
    | low hy _ _ _ => contradiction
  | low h k e _ ih =>
    cases t with
    | high _ _ _ => contradiction
    | low _ hz f r => exact .low h hz (e.trans f) (ih r)

theorem Shape.size (s : Shape R a u v) : u.length = v.length := by
  induction s <;> simp_all only [length_cons]

theorem Shape.bound (s : Shape R a u v) {k} (bounds : ∀ i ∈ a, i < k)
    (ok : Bounded k u) : Bounded k v := by
  induction s generalizing k with
  | nil => trivial
  | high _ _ _ ih =>
    refine ⟨ok.1,ih ?_ ok.2⟩
    intro i m
    simp at m
    rcases m with m|rfl
    · exact Nat.lt_succ_of_lt (bounds _ m)
    · exact Nat.lt_succ_of_lt ok.1
  | low _ hy _ _ ih =>
    exact ⟨low_bounded bounds hy,ih (fun i m => Nat.lt_succ_of_lt (bounds i m)) ok.2⟩

def Same (u v : Word) := ∀ z, z ∈ u ↔ z ∈ v

theorem Shape.det (s : Shape R a u v) (eq : Same u v)
    (hu : Legal R d a u) (hv : Legal R d a v) : u = v := by
  induction s with
  | nil => rfl
  | @high a x u v h keep _ ih =>
    -- An unmarked value can repeat. Record its tail membership separately.
    have hx : x ∈ u ↔ x ∈ v := by
      exact keep x h
    apply congrArg (x :: ·)
    apply ih _ (legal_cons.mp hu).2 (legal_cons.mp hv).2
    intro z
    by_cases hz : z = x
    · exact hz.symm ▸ hx
    · simpa [hz] using eq z
  | @low a x y u v hx hy flag _ ih =>
    obtain ⟨fu,lu⟩ := (legal_low hx).mp hu
    obtain ⟨fv,lv⟩ := (legal_low hy).mp hv
    have e : x = y := by
      by_cases e : x = y
      · exact e
      · have my := (eq y).mpr (by simp)
        have mx := (eq x).mp (by simp)
        exact ord_anti (fu y ((mem_cons.mp my).resolve_left (Ne.symm e)) hy)
          (fv x ((mem_cons.mp mx).resolve_left e) hx)
    subst y
    apply congrArg (x :: ·)
    apply ih _ lu lv
    intro z
    by_cases hz : z = x
    · exact hz.symm ▸ flag
    · simpa [hz] using eq z

def Guard (x : Nat) (w : Word) := ∀ z, x < z → ¬ [z,x] <+ w

theorem guard_cons : Guard x (y :: u) ↔ Guard x u ∧ (x < y → x ∉ u) := by
  constructor
  · intro h
    exact ⟨fun z e m => h z e (m.cons y), fun l m => h y l ((singleton_sublist.mpr m).cons_cons y)⟩
  · rintro ⟨h,k⟩ z l s
    rcases sublist_cons_iff.mp s with t | ⟨r,e,f⟩
    · exact h _ l t
    · obtain ⟨rfl,rfl⟩ := cons.inj e
      exact k l (singleton_sublist.mp f)

theorem clean_cons : Clean (x :: u) ↔ Clean u ∧ Guard x u := by
  constructor
  · exact fun h => ⟨h.sub ((Sublist.refl _).cons x),fun z e m => h x z e (m.cons_cons x)⟩
  · rintro ⟨h,k⟩ i j l s
    rcases sublist_cons_iff.mp s with t | ⟨r,e,f⟩
    · exact h i j l t
    · obtain ⟨rfl,rfl⟩ := cons.inj e
      exact k j l f

theorem Shape.guard (s : Shape R a u v) (hi : ¬ Low R a z)
    (g : Guard z u) : Guard z v := by
  induction s with
  | nil => exact g
  | @high a x u v h keep t ih =>
    rw [guard_cons] at g ⊢
    by_cases e : z < x
    · have notin : z ∉ v := fun m => g.2 e ((keep z hi).mpr m)
      exact ⟨fun i _ f => notin (f.subset (by simp)),fun _ => notin⟩
    · exact ⟨ih (high_append hi (by omega)) g.1,fun j => False.elim (e j)⟩
  | low _ k _ _ ih =>
    have l := k.lt hi
    exact guard_cons.mpr ⟨ih hi (guard_cons.mp g).1,fun j => by omega⟩

theorem Shape.clean (s : Shape R a u v) {e : Bool} (c : Clean u)
    (lu : Legal R d a u) (lv : Legal R e a v) : Clean v := by
  induction s with
  | nil => exact c
  | high h _ t ih =>
    obtain ⟨cw,g⟩ := clean_cons.mp c
    exact clean_cons.mpr ⟨ih cw (legal_cons.mp lu).2 (legal_cons.mp lv).2,t.guard (high_append h (Nat.le_refl _)) g⟩
  | @low a x y u v hx hy flag t ih =>
    obtain ⟨cw,g⟩ := clean_cons.mp c
    obtain ⟨fu,lu⟩ := (legal_low hx).mp lu
    obtain ⟨fv,lv⟩ := (legal_low hy).mp lv
    have cv := ih cw lu lv
    refine clean_cons.mpr ⟨cv,?_⟩
    by_cases m : y ∈ v
    · have n := flag.mpr m
      cases t with
      | nil => simp at n
      | @high _ i _ _ h _ _ =>
        have le := hx.lt h
        exact False.elim ((guard_cons.mp g).2 le ((mem_cons.mp n).resolve_left (by omega)))
      | @low _ i j r s hi hj _ _ =>
        have same' : y = j := by
          by_cases f : y = j
          · exact f
          exact ord_anti (fv j (by simp) hj)
            ((legal_low hj |>.mp lv).1 y ((mem_cons.mp m).resolve_left f) hy)
        subst j
        exact guard_cons.mpr ⟨(clean_cons.mp cv).2,fun l => by omega⟩
    · exact fun _ _ f => m (f.subset (by simp))

end Wilf.Tail
