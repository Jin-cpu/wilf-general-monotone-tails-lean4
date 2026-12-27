import Init
/-! Pascal coefficients, anti-diagonal sums and the three weighted local
identities. All functions have exact integer values. The indices x,y of a
diagonal are the actual block lengths minus one. -/
namespace Wilf.Kernel

def C : Nat → Nat → Int
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, j+1 => C n j + C n (j+1)

@[simp] theorem zero (n : Nat) : C n 0 = 1 := by cases n <;> rfl
@[simp] theorem topzero (i : Nat) : C 0 (i+1) = 0 := rfl
theorem pascal (n j : Nat) : C (n+1) (j+1) = C n j + C n (j+1) := rfl

theorem nonneg (n j : Nat) : 0 ≤ C n j := by
  induction n generalizing j with
  | zero => cases j <;> simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j => rw [pascal]; exact Int.add_nonneg (ih _) (ih _)

theorem pos {n j : Nat} (h : j ≤ n) : 0 < C n j := by
  induction n generalizing j with
  | zero => have : j = 0 := by omega
            simp [this]
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [pascal]
      have := ih (j:=j) (by omega)
      have := nonneg n (j+1)
      omega

@[simp] theorem one (n : Nat) : C n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pascal,zero,ih]; omega

theorem absorb (n j : Nat) :
    ((n:Int)+1)*C n j = ((j:Int)+1)*C (n+1) (j+1) := by
  induction n generalizing j with
  | zero => cases j <;> simp [pascal]
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      have h := ih j
      have g := ih (j+1)
      rw [pascal n j, pascal (n+1) (j+1)]
      simp only [Int.natCast_succ] at g ⊢
      rw [pascal n j] at h ⊢
      rw [pascal n (j+1)] at g ⊢
      grind only

theorem square_y (y : Nat) :
    ((y:Int)+1)*((y:Int)+1) = C (y+1) 1 + 2*C (y+1) 2 := by
  have h := absorb y 1
  simp only [one] at h ⊢
  grind only

/-- Sum f(x,y) over x+y=n, including the endpoints. -/
def diag : Nat → (Nat → Nat → Int) → Int
  | 0, f => f 0 0
  | n+1, f => diag n (fun x y => f x (y+1)) + f (n+1) 0

theorem split_y (n : Nat) (f : Nat → Nat → Int) :
    diag (n+1) f = diag n (fun x y => f x (y+1)) + f (n+1) 0 := rfl

theorem split_x (n : Nat) (f : Nat → Nat → Int) :
    diag (n+1) f = f 0 (n+1) + diag n (fun x y => f (x+1) y) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [diag, ih, split_y n]
    exact Int.add_assoc _ _ _

theorem flip (n : Nat) (f : Nat → Nat → Int) :
    diag n (fun x y => f y x) = diag n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [diag, split_x n f, ih (fun x y => f (x+1) y)]
    exact Int.add_comm _ _

theorem diag_add (n : Nat) (f g : Nat → Nat → Int) :
    diag n (fun x y => f x y + g x y) = diag n f + diag n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [diag, split_y n f, split_y n g, ih (fun x y => f x (y+1)) (fun x y => g x (y+1))]
    omega

theorem diag_sub (n : Nat) (f g : Nat → Nat → Int) :
    diag n (fun x y => f x y - g x y) = diag n f - diag n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [diag, split_y n f, split_y n g, ih (fun x y => f x (y+1)) (fun x y => g x (y+1))]
    omega

theorem diag_smul (n : Nat) (a : Int) (f : Nat → Nat → Int) :
    diag n (fun x y => a * f x y) = a * diag n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [diag, split_y n f, ih (fun x y => f x (y+1)), Int.mul_add]

theorem diag_const (n : Nat) (a : Int) :
    diag n (fun _ _ => a) = ((n:Int)+1)*a := by
  induction n with
  | zero => simp [diag]
  | succ n ih => rw [diag, ih]; grind only

theorem vandermonde (n a b : Nat) :
    diag n (fun x y => C x a * C y b) = C (n+1) (a+b+1) := by
  induction n generalizing b with
  | zero => cases a <;> cases b <;> simp [diag,pascal]
            rfl
  | succ n ih =>
    cases b with
    | zero =>
      rw [diag, pascal (n+1) (a+0)]
      simpa [Int.add_comm] using congrArg (fun t : Int => t + C (n+1) a) (ih 0)
    | succ b =>
      rw [diag]
      simp only [pascal _ b, Int.mul_add, topzero, Int.mul_zero, Int.add_zero]
      rw [diag_add _ (fun x y => C x a * C y b) (fun x y => C x a * C y (b+1)),
          ih, ih, pascal (n+1) (a+(b+1))]
      rfl

theorem shifted (n a b : Nat) :
    diag n (fun x y => C x a * C (y+1) (b+1)) = C (n+2) (a+(b+1)+1) := by
  have h := vandermonde (n+1) a (b+1)
  rw [diag, topzero, Int.mul_zero, Int.add_zero] at h
  exact h

def G (k : Nat) : Int := 2*C (k+2) 6 + 3*C (k+2) 5
def H (k : Nat) : Int := G k + 2*C (k+1) 3
def alpha (k : Nat) : Int := 2*C (k+1) 3 - 2*(k:Int) + 2
def W (k : Nat) : Int := G k + 6*C (k+1) 3 + 4*(k:Int) - 4

theorem step_G {k : Nat} (hk : 2 ≤ k) : G k < G (k+1) := by
  unfold G
  rw [pascal (k+2) 5, pascal (k+2) 4]
  have := pos (j:=4) (n:=k+2) (by omega)
  have := nonneg (k+2) 5
  simp only [Nat.reduceAdd]
  omega

theorem step_H {k : Nat} (hk : 1 ≤ k) : H k < H (k+1) := by
  by_cases h : k = 1
  · subst k; decide
  have := step_G (k:=k) (by omega)
  have := nonneg (k+1) 2
  unfold H
  rw [pascal (k+1) 2]
  simp only [Nat.reduceAdd]
  omega

theorem step_alpha {k : Nat} (hk : 2 ≤ k) : alpha k < alpha (k+1) := by
  unfold alpha
  rw [pascal (k+1) 2, pascal k 1, one]
  have := nonneg k 2
  simp only [Nat.reduceAdd]
  omega

theorem step_W {k : Nat} (hk : 2 ≤ k) : W k < W (k+1) := by
  have := step_G hk
  have := nonneg (k+1) 2
  unfold W
  rw [pascal (k+1) 2]
  simp only [Nat.reduceAdd]
  omega

end Wilf.Kernel
