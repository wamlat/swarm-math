import Subthree.PivotEntropySquare

/-! Split the discrepancy in the entropy sum into two centered actions and the shorter discrepancy. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Pivot
open Retain
variable {H G : Type} [Fintype H] [Fintype G]
  {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix K W ℝ} {e : I × J ≃ L}

open Observe
variable {m k : ℕ}

open Ent

def rowCost (ν : Weights V) (f : V → ℝ) := ν.mean fun y => xlog (f y)

def remainder (ν : Weights V) (f : Fin k → W → V → ℝ) (w : Fin k → W) :=
  rowCost ν (product f w) - ∑ a, rowCost ν (f a (w a))

lemma cost_mul (ν : Weights V) (f g : V → ℝ) :
    rowCost ν (fun y => f y*g y) =
      ν.mean (fun y => (f y-1)*xlog (g y)) + ν.mean (fun y => (g y-1)*xlog (f y)) +
        (rowCost ν f + rowCost ν g) := by
  simp only [rowCost,xlog_mul,sub_mul,one_mul,Weights.mean_sub,Weights.mean_add,
    mul_comm (xlog (f _)) (g _)]
  ring

omit [Fintype W] in
lemma remainder_cons (ν : Weights V) (f : Fin (k+1) → W → V → ℝ) (b : Fin k → W) (w : W) :
    remainder ν f (Observe.cons w b) =
      Ent.action ν (fun i y => f 0 i y - 1)
        (fun y => xlog (product (fun a => f a.succ) b y)) w +
      Ent.action ν (fun u y => product (fun a => f a.succ) u y - 1)
        (fun y => xlog (f 0 w y)) b + remainder ν (fun a => f a.succ) b := by
  have he : product f (Observe.cons w b) =
      fun y => f 0 w y * product (fun a => f a.succ) b y := by
    funext y
    unfold product
    rw [Fin.prod_univ_succ]
    simp only [Observe.cons,Fin.cons_zero,Fin.cons_succ]
  unfold remainder
  rw [he,cost_mul,Fin.sum_univ_succ]
  simp only [Observe.cons,Fin.cons_zero,Fin.cons_succ,Ent.action]
  ring

lemma three_square (a b c : ℝ) : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  linarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]


end Pivot

end Residual

end Subthree.Frob
