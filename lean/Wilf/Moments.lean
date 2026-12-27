import Wilf.Kernel
/-! Consequences of the finite prefix formula, conditional on the tables.
Each atom q^x is tested by an arbitrary integer-valued function f(x).
No assumptions on prefix length or table size are used. -/
namespace Wilf.Moments
open Wilf.Kernel

abbrev Test := Nat → Int
def inc (f : Test) (h x : Nat) := f (x+h) - f x
def mixed (f : Test) (a b x : Nat) := inc f a (x+b) - inc f a x
def triple (f : Test) (a b c x : Nat) :=
  mixed f a b x - mixed f a b (x+c)
def Rising (f : Test) : Prop := ∀ {x y}, x < y → f x < f y
def Convex (f : Test) : Prop :=
  ∀ {h x y : Nat}, 0 < h → x < y → inc f h x < inc f h y

def power (r : Nat) : Test := fun x => (x:Int)^r

theorem pow_rises {r : Nat} (hr : 0 < r) : Rising (power r) := by
  intro x y h
  unfold power
  rw [← Int.natCast_pow, ← Int.natCast_pow]
  exact Int.ofNat_lt.mpr (Nat.pow_lt_pow_left h (by omega))

theorem inc_positive {f : Test} (hf : Rising f) {h : Nat} (hh : 0 < h) (x : Nat) :
    0 < inc f h x := by
  have := hf (x:=x) (y:=x+h) (by omega)
  unfold inc
  omega

theorem inc_step (r h x : Nat) :
    inc (power (r+1)) h x =
    (x:Int)*inc (power r) h x + (h:Int)*power r (x+h) := by
  simp only [inc,power,Int.pow_succ,Int.natCast_add]
  grind only

theorem pow_convex {r : Nat} (hr : 2 ≤ r) : Convex (power r) := by
  obtain ⟨n,rfl⟩ : ∃ n, r = n+2 := ⟨r-2, by omega⟩
  clear hr
  induction n with
  | zero =>
    intro h x y hh xy
    have := Int.mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr xy) (c:=(h:Int)) (by omega)
    simp only [inc,power,Int.natCast_add,Nat.reduceAdd,Int.pow_succ,Int.pow_zero,Int.one_mul]
    grind only
  | succ n ih =>
    intro h x y hh xy
    have pos : Rising (power (n+2)) := pow_rises (r:=n+2) (by omega)
    have l := Int.mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr xy) (inc_positive pos hh x)
    have u := Int.mul_lt_mul_of_pos_left (ih hh xy) (c:=(y:Int)) (by omega)
    have v := Int.mul_lt_mul_of_pos_left (pos (x:=x+h) (y:=y+h) (by omega))
      (c:=(h:Int)) (by omega)
    change inc (power (n+2+1)) h x < inc (power (n+2+1)) h y
    rw [inc_step (n+2) h x,inc_step (n+2) h y]
    omega

structure Nested where
  b : Nat
  c : Nat
  a : Nat
  i : Nat
  j : Nat
  bpos : 0 < b
  cpos : 0 < c
  bound : i < 2*a

def low (w : Nested) (k : Nat) := w.b + if k = 2 then w.i else 0
def pairs (k : Nat) := (C k 2).toNat
def high (w : Nested) (k : Nat) := w.b + k*w.a + pairs k*w.j
def nested (w : Nested) (f : Test) (k : Nat) :=
  inc f w.c (high w k) - inc f w.c (low w k)

theorem pairs_step (k : Nat) : pairs (k+1) = k + pairs k := by
  have := nonneg k 2
  unfold pairs
  rw [pascal k 1,one]
  simp only [Nat.reduceAdd]
  omega

theorem high_step (w : Nested) (k : Nat) : high w k < high w (k+1) := by
  have := w.bound
  unfold high
  rw [pairs_step,Nat.add_mul k 1,Nat.one_mul,Nat.add_mul k (pairs k)]
  omega

theorem high_gt (w : Nested) {k : Nat} (hk : 2 ≤ k) : low w k < high w k := by
  have ha := w.bound
  have l := Nat.mul_le_mul_right w.a hk
  unfold low high
  split <;> omega

theorem nested_pos (w : Nested) {f : Test} (cv : Convex f) {k : Nat} (hk : 2 ≤ k) :
    0 < nested w f k := by
  have := cv w.cpos (high_gt w hk)
  unfold nested
  omega

theorem nested_step (w : Nested) {f : Test} (cv : Convex f) {k : Nat} (hk : 2 ≤ k) :
    nested w f k < nested w f (k+1) := by
  have a := cv w.cpos (high_step w k)
  have d : low w (k+1) ≤ low w k := by
    simp [low,show k+1 ≠ 2 from by omega]
  unfold nested
  rcases Nat.eq_or_lt_of_le d with eq|lt
  · rw [eq]; omega
  · have := cv w.cpos lt
    omega

structure Tight where
  b : Nat
  gamma : List Nat
  bpos : 0 < b

def tight (w : Tight) (f : Test) (k : Nat) :=
  G k * inc f w.b 0 + alpha k * inc f w.b w.b +
  (2*(k:Int)-2) * inc f w.b (2*w.b) -
    (w.gamma.map (fun g => mixed f w.b g (2*w.b))).sum

theorem tight_step (w : Tight) {f : Test} (hf : Rising f) {k : Nat} (hk : 2 ≤ k) :
    tight w f k < tight w f (k+1) := by
  have l := Int.mul_lt_mul_of_pos_right (step_G hk) (inc_positive hf w.bpos 0)
  have m := Int.mul_lt_mul_of_pos_right (step_alpha hk) (inc_positive hf w.bpos w.b)
  have h := Int.mul_lt_mul_of_pos_right (show 2*(k:Int)-2 < 2*↑(k+1:Nat)-2 from by omega)
    (inc_positive hf w.bpos (2*w.b))
  unfold tight
  omega

structure PartialRow where
  a : Nat
  b : Nat
  a' : Nat
  b' : Nat
  bpos : 0 < b

def partialTerm (w : PartialRow) (f : Test) (k : Nat) :=
  mixed f w.a' (k*w.b) (w.a+w.b+w.b') - triple f w.a w.b w.b' w.b

theorem partial_step (w : PartialRow) {f : Test} (cv : Convex f) (k : Nat) :
    partialTerm w f k ≤ partialTerm w f (k+1) := by
  by_cases h : w.a' = 0
  · simp [partialTerm,h,mixed,inc]
  have hp := w.bpos
  have := cv (h:=w.a') (x:=w.a+w.b+w.b'+k*w.b) (y:=w.a+w.b+w.b'+(k+1)*w.b)
    (by omega) (by rw [Nat.add_mul,Nat.one_mul]; omega)
  unfold partialTerm mixed
  omega

def total {α : Type} (w : List α) (g : α → Int) := (w.map g).sum

theorem mono_total {α : Type} (w : List α) (g f : α → Int) (h : ∀ x, g x ≤ f x) :
    total w g ≤ total w f := by
  induction w with
  | nil => exact Int.le_refl _
  | cons a w ih =>
    change g a + total w g ≤ f a + total w f
    have := h a
    omega

theorem strict_total {α : Type} {w : List α} (ne : w ≠ [])
    (g f : α → Int) (h : ∀ x, g x < f x) : total w g < total w f := by
  cases w with
  | nil => contradiction
  | cons a w =>
    change g a + total w g < f a + total w f
    have l := mono_total w g f (fun x => Int.le_of_lt (h x))
    have := h a
    omega

/-- At an early offset the two other lists are empty. At offset four the
tight list is nonempty. Strictness requires a row of at least one kind. -/
structure Tables where
  nests : List Nested
  base : List Tight
  both : List PartialRow
  nonempty : nests ≠ [] ∨ base ≠ []

def value (T : Tables) (f : Test) (k : Nat) :=
  total T.nests (fun w => nested w f k) + total T.base (fun w => tight w f k) +
  total T.both (fun w => partialTerm w f k)

theorem early_positive {ws : List Nested} (ne : ws ≠ []) {f : Test} (cv : Convex f)
    {k : Nat} (hk : 2 ≤ k) : 0 < total ws (fun w => nested w f k) := by
  have t := strict_total ne (fun _ => 0) (fun w => nested w f k)
    (fun w => nested_pos w cv hk)
  have e : total ws (fun _ => 0) = 0 := by
    clear ne t
    induction ws with
    | nil => rfl
    | cons a w ih =>
      change (0:Int) + total w _ = _
      rw [ih,Int.zero_add]
  rw [e] at t
  exact t

theorem value_step (T : Tables) {f : Test} (hf : Rising f) (cv : Convex f)
    {k : Nat} (hk : 2 ≤ k) : value T f k < value T f (k+1) := by
  have a := mono_total T.nests (fun w => nested w f k) (fun w => nested w f (k+1))
    (fun w => Int.le_of_lt (nested_step w cv hk))
  have b := mono_total T.base (fun w => tight w f k) (fun w => tight w f (k+1))
    (fun w => Int.le_of_lt (tight_step w hf hk))
  have d := mono_total T.both (fun w => partialTerm w f k) (fun w => partialTerm w f (k+1))
    (fun w => partial_step w cv k)
  unfold value
  rcases T.nonempty with l|r
  · have := strict_total l (fun w => nested w f k) (fun w => nested w f (k+1))
      (fun w => nested_step w cv hk)
    omega
  · have := strict_total r (fun w => tight w f k) (fun w => tight w f (k+1))
      (fun w => tight_step w hf hk)
    omega

theorem lower (T : Tables) {f : Test} (hf : Rising f) (cv : Convex f)
    {k : Nat} (hk : 2 ≤ k) (n : Nat) :
    value T f k + ↑n ≤ value T f (k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := value_step T hf cv (k:=k+n) (by omega)
    rw [← Nat.add_assoc]
    omega

theorem strictly (T : Tables) {f : Test} (hf : Rising f) (cv : Convex f)
    {a b : Nat} (ha : 2 ≤ a) (lt : a < b) : value T f a < value T f b := by
  have := lower T hf cv ha (b-a)
  rw [show a+(b-a) = b from by omega] at this
  omega

theorem unique_zero (T : Tables) {f : Test} (hf : Rising f) (cv : Convex f)
    {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (za : value T f a = 0) (zb : value T f b = 0) : a = b := by
  by_cases h : a < b
  · have := strictly T hf cv ha h
    omega
  by_cases t : b < a
  · have := strictly T hf cv hb t
    omega
  omega

theorem power_unique_zero (T : Tables) {r a b : Nat} (hr : 2 ≤ r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (za : value T (power r) a = 0) (zb : value T (power r) b = 0) : a = b :=
  unique_zero T (pow_rises (by omega)) (pow_convex hr) ha hb za zb

theorem power_unbounded (T : Tables) {r : Nat} (hr : 2 ≤ r) (target : Int) :
    ∃ K, ∀ k, K ≤ k → target < value T (power r) k := by
  refine ⟨3+(target-value T (power r) 2).toNat, ?_⟩
  intro k hk
  have lo := lower T (pow_rises (r:=r) (by omega)) (pow_convex hr) (k:=2) (by decide) (k-2)
  rw [show 2+(k-2) = k from by omega] at lo
  omega

theorem inc_linear (h x : Nat) : inc (power 1) h x = (h:Int) := by
  simp only [inc,power,Int.pow_succ,Int.pow_zero,Int.one_mul,Int.natCast_add]
  omega

theorem inc_square (h x : Nat) :
    inc (power 2) h x = 2*(h:Int)*x+(h:Int)^2 := by
  simp only [inc,power,Int.natCast_add]
  grind only

theorem mixed_linear (a b x : Nat) : mixed (power 1) a b x = 0 := by
  simp [mixed,inc_linear]

theorem mixed_square (a b x : Nat) :
    mixed (power 2) a b x = 2*(a:Int)*b := by
  simp only [mixed,inc_square,Int.natCast_add]
  grind only

theorem nested_square (w : Nested) (k : Nat) :
    nested w (power 2) k = 2*(w.c:Int)*((high w k:Int)-↑(low w k)) := by
  simp only [nested,inc_square]
  grind only

theorem tight_linear (w : Tight) (k : Nat) :
    tight w (power 1) k = H k * w.b := by
  have s : (w.gamma.map (fun g => mixed (power 1) w.b g (2*w.b))).sum = 0 := by
    induction w.gamma with
    | nil => rfl
    | cons a xs ih => rw [List.map_cons,List.sum_cons,ih,mixed_linear,Int.zero_add]
  rw [tight,s]
  simp only [inc_linear,alpha,H]
  grind only

theorem tight_square (w : Tight) (k : Nat) :
    tight w (power 2) k = W k * (w.b:Int)^2 - 2*(w.b:Int)*w.gamma.sum := by
  have s : (w.gamma.map (fun g => mixed (power 2) w.b g (2*w.b))).sum =
           2*(w.b:Int)*w.gamma.sum := by
    induction w.gamma with
    | nil => simp
    | cons a xs ih =>
      rw [List.map_cons,List.sum_cons,List.sum_cons,ih,mixed_square,Int.natCast_add,Int.mul_add]
  rw [tight,s]
  simp only [inc_square,Int.natCast_mul,Int.natCast_zero,alpha,W]
  grind only

theorem partial_square (w : PartialRow) (k : Nat) :
    partialTerm w (power 2) k = 2*(k:Int)*w.b*w.a' := by
  simp only [partialTerm,triple,mixed_square,Int.natCast_mul]
  grind only

theorem total_zero {α : Type} (w : List α) : total w (fun _ => 0) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (0:Int) + total w _ = _
    rw [ih,Int.zero_add]

theorem first_formula (T : Tables) (k : Nat) :
    value T (power 1) k = total T.base (fun w => H k * w.b) := by
  have n : (fun w => nested w (power 1) k) = (fun _ => 0) := by
    funext w
    simp [nested,inc_linear]
  have p : (fun w => partialTerm w (power 1) k) = (fun _ => 0) := by
    funext w
    simp [partialTerm,triple,mixed_linear]
  simp only [value,n,p,tight_linear,total_zero,Int.zero_add,Int.add_zero]

theorem square_formula (T : Tables) (k : Nat) :
    value T (power 2) k =
    total T.nests (fun w => 2*(w.c:Int)*((high w k:Int)-↑(low w k))) +
    total T.base (fun w => W k * (w.b:Int)^2 - 2*(w.b:Int)*w.gamma.sum) +
    total T.both (fun w => 2*(k:Int)*w.b*w.a') := by
  simp only [value,nested_square,tight_square,partial_square]

def constantTables (h : Nat) : Tables :=
  ⟨[], [⟨1,[h],by decide⟩], [], Or.inr (by simp)⟩

theorem constant_square (k h : Nat) :
    value (constantTables h) (power 2) k = W k - 2*(h:Int) := by
  rw [square_formula]
  simp [total,constantTables]

theorem constant_square_iff (k h : Nat) :
    value (constantTables h) (power 2) k = 0 ↔ W k = 2*(h:Int) := by
  rw [constant_square]
  omega

example : value (constantTables 5) (power 2) 2 = 0 := by rw [constant_square]; decide
example : value (constantTables 46) (power 2) 4 = 0 := by rw [constant_square]; decide
example : value (constantTables 227) (power 2) 6 = 0 := by rw [constant_square]; decide

theorem choose5_eight (n : Nat) :
    C (n+8) 5 = C n 5 + 8*C n 4 + 28*C n 3 + 56*C n 2 + 70*C n 1 + 56 := by
  have e00 : C (n+1) 1 = C (n+0) 0 + C (n+0) 1 := pascal (n+0) 0
  have e01 : C (n+1) 2 = C (n+0) 1 + C (n+0) 2 := pascal (n+0) 1
  have e02 : C (n+1) 3 = C (n+0) 2 + C (n+0) 3 := pascal (n+0) 2
  have e03 : C (n+1) 4 = C (n+0) 3 + C (n+0) 4 := pascal (n+0) 3
  have e04 : C (n+1) 5 = C (n+0) 4 + C (n+0) 5 := pascal (n+0) 4
  have e10 : C (n+2) 1 = C (n+1) 0 + C (n+1) 1 := pascal (n+1) 0
  have e11 : C (n+2) 2 = C (n+1) 1 + C (n+1) 2 := pascal (n+1) 1
  have e12 : C (n+2) 3 = C (n+1) 2 + C (n+1) 3 := pascal (n+1) 2
  have e13 : C (n+2) 4 = C (n+1) 3 + C (n+1) 4 := pascal (n+1) 3
  have e14 : C (n+2) 5 = C (n+1) 4 + C (n+1) 5 := pascal (n+1) 4
  have e20 : C (n+3) 1 = C (n+2) 0 + C (n+2) 1 := pascal (n+2) 0
  have e21 : C (n+3) 2 = C (n+2) 1 + C (n+2) 2 := pascal (n+2) 1
  have e22 : C (n+3) 3 = C (n+2) 2 + C (n+2) 3 := pascal (n+2) 2
  have e23 : C (n+3) 4 = C (n+2) 3 + C (n+2) 4 := pascal (n+2) 3
  have e24 : C (n+3) 5 = C (n+2) 4 + C (n+2) 5 := pascal (n+2) 4
  have e30 : C (n+4) 1 = C (n+3) 0 + C (n+3) 1 := pascal (n+3) 0
  have e31 : C (n+4) 2 = C (n+3) 1 + C (n+3) 2 := pascal (n+3) 1
  have e32 : C (n+4) 3 = C (n+3) 2 + C (n+3) 3 := pascal (n+3) 2
  have e33 : C (n+4) 4 = C (n+3) 3 + C (n+3) 4 := pascal (n+3) 3
  have e34 : C (n+4) 5 = C (n+3) 4 + C (n+3) 5 := pascal (n+3) 4
  have e40 : C (n+5) 1 = C (n+4) 0 + C (n+4) 1 := pascal (n+4) 0
  have e41 : C (n+5) 2 = C (n+4) 1 + C (n+4) 2 := pascal (n+4) 1
  have e42 : C (n+5) 3 = C (n+4) 2 + C (n+4) 3 := pascal (n+4) 2
  have e43 : C (n+5) 4 = C (n+4) 3 + C (n+4) 4 := pascal (n+4) 3
  have e44 : C (n+5) 5 = C (n+4) 4 + C (n+4) 5 := pascal (n+4) 4
  have e50 : C (n+6) 1 = C (n+5) 0 + C (n+5) 1 := pascal (n+5) 0
  have e51 : C (n+6) 2 = C (n+5) 1 + C (n+5) 2 := pascal (n+5) 1
  have e52 : C (n+6) 3 = C (n+5) 2 + C (n+5) 3 := pascal (n+5) 2
  have e53 : C (n+6) 4 = C (n+5) 3 + C (n+5) 4 := pascal (n+5) 3
  have e54 : C (n+6) 5 = C (n+5) 4 + C (n+5) 5 := pascal (n+5) 4
  have e60 : C (n+7) 1 = C (n+6) 0 + C (n+6) 1 := pascal (n+6) 0
  have e61 : C (n+7) 2 = C (n+6) 1 + C (n+6) 2 := pascal (n+6) 1
  have e62 : C (n+7) 3 = C (n+6) 2 + C (n+6) 3 := pascal (n+6) 2
  have e63 : C (n+7) 4 = C (n+6) 3 + C (n+6) 4 := pascal (n+6) 3
  have e64 : C (n+7) 5 = C (n+6) 4 + C (n+6) 5 := pascal (n+6) 4
  have e70 : C (n+8) 1 = C (n+7) 0 + C (n+7) 1 := pascal (n+7) 0
  have e71 : C (n+8) 2 = C (n+7) 1 + C (n+7) 2 := pascal (n+7) 1
  have e72 : C (n+8) 3 = C (n+7) 2 + C (n+7) 3 := pascal (n+7) 2
  have e73 : C (n+8) 4 = C (n+7) 3 + C (n+7) 4 := pascal (n+7) 3
  have e74 : C (n+8) 5 = C (n+7) 4 + C (n+7) 5 := pascal (n+7) 4
  simp only [zero,Nat.add_zero] at *
  omega

theorem parity_step (k : Nat) : W (k+8) % 2 = W k % 2 := by
  have e := choose5_eight (k+2)
  rw [show k+2+8 = k+8+2 from by omega] at e
  unfold W G
  omega

theorem parity (k : Nat) :
    W k % 2 = 1 ↔ k % 8 = 3 ∨ k % 8 = 5 := by
  if h : k < 8 then
    have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  else
    have h8 : W k % 2 = W (k-8) % 2 := by
      simpa only [Nat.sub_add_cancel (show 8 ≤ k from by omega)] using parity_step (k-8)
    rw [h8,parity (k-8)]
    omega
termination_by k

theorem constant_failure (k : Nat) (hk : 2 ≤ k) :
    (∃ h : Nat, 4 ≤ h ∧ value (constantTables h) (power 2) k = 0) ↔
       k % 8 ≠ 3 ∧ k % 8 ≠ 5 := by
  have hp := parity k
  have lo : 10 ≤ W k := by
    obtain ⟨i,rfl⟩ : ∃ i, k = 2+i := ⟨k-2,by omega⟩
    clear hp hk
    induction i with
    | zero => decide
    | succ i ih =>
      have := step_W (k:=2+i) (by omega)
      rw [← Nat.add_assoc]
      omega
  constructor
  · rintro ⟨h,_,z⟩
    rw [constant_square_iff] at z
    omega
  · intro ok
    refine ⟨(W k / 2).toNat, by omega, ?_⟩
    rw [constant_square_iff]
    omega

end Wilf.Moments
