import Wilf.Kernel
/-! Exact sums of the signed two-block local kernels. The constants in a
separator count cancel, so the weight is the first raw block length x+1. -/
namespace Wilf.Kernel

def alt (f : Nat → Nat → Int) (x y : Nat) : Int := f x y - f y x

theorem alt_zero (n : Nat) (f : Nat → Nat → Int) :
    diag n (alt f) = 0 := by
  unfold alt
  rw [diag_sub n f (fun x y => f y x), flip n f]
  omega

theorem weighted_alt (n : Nat) (f : Nat → Nat → Int) (b : Int) :
    diag n (fun x y => ((x:Int)+1+b)*alt f x y) =
    diag n (fun x y => ((x:Int)-y)*f x y) := by
  let u := fun (x y : Nat) => ((x:Int)+1+b)*f x y
  let v := fun (x y : Nat) => ((y:Int)+1+b)*f x y
  calc
    _ = diag n (fun x y => u x y - v y x) := by
      simp only [alt,u,v,Int.mul_sub]
    _ = diag n (fun x y => u x y - v x y) := by
      rw [diag_sub n u (fun x y => v y x),flip n v,diag_sub n u v]
    _ = _ := by
      apply congrArg (diag n)
      funext x y
      unfold u v
      grind only

def g (x y : Nat) : Int := ((y:Int)+1)*C x 3 - ((x:Int)+1)*C y 3
def bump (x : Nat) : Int := ↑(x-1)
def h (x y : Nat) : Int := g x y + (((y:Int)+1)*bump x - ((x:Int)+1)*bump y)
def mark3 (x : Nat) : Int := if 2 ≤ x then 1 else 0
def cubic (x y : Nat) : Int := mark3 x - mark3 y
def weight (k : Nat) (base : Int) (f : Nat → Nat → Int) :=
  diag k (fun x y => ((x:Int)+1+base)*f x y)

theorem g_loc (x y : Nat) :
    ((x:Int)-y)*(((y:Int)+1)*C x 3) =
    3*(C x 3 * C (y+1) 1) + 4*(C x 4 * C (y+1) 1) - 2*(C x 3 * C (y+1) 2) := by
  have a := absorb x 3
  rw [pascal x 3] at a
  have b := square_y y
  simp only [one,Int.natCast_succ,Nat.reduceAdd] at a b ⊢
  grind only

theorem weight_g (k : Nat) (base : Int) : weight k base g = G k := by
  unfold weight
  rw [show g = alt (fun x y => ((y:Int)+1)*C x 3) from rfl,
      weighted_alt]
  simp only [g_loc]
  let f := fun x y => C x 3 * C (y+1) 1
  let t := fun x y => C x 4 * C (y+1) 1
  let u := fun x y => C x 3 * C (y+1) 2
  rw [diag_sub k (fun x y => 3*f x y + 4*t x y) (fun x y => 2*u x y),
    diag_add k (fun x y => 3*f x y) (fun x y => 4*t x y),
    diag_smul k 3 f, diag_smul k 4 t, diag_smul k 2 u]
  have e : diag k f = C (k+2) 5 := shifted k 3 0
  have s : diag k t = C (k+2) 6 := shifted k 4 0
  have r : diag k u = C (k+2) 6 := shifted k 3 1
  rw [e,s,r]
  unfold G
  omega

theorem bump_loc (x y : Nat) :
    ((↑(x+1:Nat):Int)-y)*(((y:Int)+1)*bump (x+1)) =
    2*(C x 1 * C (y+1) 1) + 2*(C x 2 * C (y+1) 1) - 2*(C x 1 * C (y+1) 2) := by
  have a := absorb x 1
  rw [pascal x 1] at a
  have b := square_y y
  simp only [one,Int.natCast_succ,Nat.reduceAdd,bump,Nat.add_sub_cancel] at a b ⊢
  grind only

theorem weight_bump (k : Nat) (base : Int) :
    weight k base (alt (fun x y => ((y:Int)+1)*bump x)) = 2*C (k+1) 3 := by
  unfold weight
  rw [weighted_alt]
  cases k with
  | zero => decide
  | succ n =>
    rw [split_x]
    simp only [bump_loc,show bump 0 = 0 from rfl,Int.mul_zero,Int.zero_add]
    let f := fun x y => C x 1 * C (y+1) 1
    let t := fun x y => C x 2 * C (y+1) 1
    let u := fun x y => C x 1 * C (y+1) 2
    rw [diag_sub n (fun x y => 2*f x y + 2*t x y) (fun x y => 2*u x y),
      diag_add n (fun x y => 2*f x y) (fun x y => 2*t x y),
      diag_smul n 2 f, diag_smul n 2 t, diag_smul n 2 u]
    have e : diag n f = C (n+2) 3 := shifted n 1 0
    have s : diag n t = C (n+2) 4 := shifted n 2 0
    have r : diag n u = C (n+2) 4 := shifted n 1 1
    rw [e,s,r,show n+1+1 = n+2 from rfl]
    omega

theorem weight_h (k : Nat) (base : Int) : weight k base h = H k := by
  let f := alt (fun x y => ((y:Int)+1)*bump x)
  calc
    _ = weight k base g + weight k base f := by
      unfold weight h
      simp only [Int.mul_add]
      exact diag_add k (fun x y => ((x:Int)+1+base)*g x y) (fun x y => ((x:Int)+1+base)*f x y)
    _ = _ := by rw [weight_g,show weight k base f = _ from weight_bump k base]; rfl

theorem weight_cubic {k : Nat} (hk : 2 ≤ k) (base : Int) :
    weight k base cubic = 2*(k:Int)-2 := by
  unfold weight
  rw [show cubic = alt (fun x _ => mark3 x) from rfl,weighted_alt]
  obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
  rw [split_x (n+1),split_x n]
  have e : (fun x y : Nat => ((↑(x+1+1:Nat):Int)-y)*mark3 (x+1+1)) =
           (fun x y => alt (fun x _ => (x:Int)) x y + 2) := by
    funext x y
    simp [mark3,alt]
    omega
  rw [e, diag_add n (alt (fun x _ => (x:Int))) (fun _ _ => 2),
      alt_zero,diag_const]
  simp [mark3]
  omega

end Wilf.Kernel
