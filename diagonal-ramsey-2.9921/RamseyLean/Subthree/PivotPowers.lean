import Subthree.PivotLinearAction

/-! Transfer entry moments to column norms and to arbitrary finite products. -/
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

def powerAvg (μ : Weights W) (ν : Weights V) (f : W → V → ℝ) (p : ℕ) :=
  μ.mean fun w => ν.mean fun y => (f w y)^(2*p)

lemma power_nn (μ : Weights W) (ν : Weights V) (f : W → V → ℝ) (p : ℕ) :
    0 ≤ powerAvg μ ν f p :=
  μ.mean_nonneg fun _ => ν.mean_nonneg fun _ => (even_two_mul _).pow_nonneg _

lemma power_column (μ : Weights W) (ν : Weights V) (f : W → V → ℝ) (p : ℕ) :
    ν.mean (fun y => ‖column μ f y‖^p) ≤ 1 + powerAvg μ ν f p := by
  unfold powerAvg
  rw [Weights.mean_comm μ ν,← ν.mean_const 1,← Weights.mean_add]
  apply ν.mean_mono
  intro y
  apply (Slots.power_double _ _).trans
  rw [pow_mul,column_sq]
  simp_rw [pow_mul]
  exact add_le_add le_rfl (mean_power μ (fun _ => sq_nonneg _) _)

lemma prod_even (a b : ℝ) (p : ℕ) :
    (a*b)^(2*p) ≤ a^(2*(2*p)) + b^(2*(2*p)) := by
  rw [mul_pow,Nat.mul_comm 2 (2*p),pow_mul a (2*p),pow_mul b (2*p)]
  nlinarith only [sq_nonneg (a^(2*p) - b^(2*p)),sq_nonneg (a^(2*p)),sq_nonneg (b^(2*p))]

lemma power_succ (μ : Weights W) (ν : Weights V) (f : Fin (k+1) → W → V → ℝ) (p : ℕ) :
    powerAvg (draws (k+1) μ) ν (product f) p ≤ powerAvg μ ν (f 0) (2*p) +
      powerAvg (draws k μ) ν (product fun a => f a.succ) (2*p) := by
  unfold powerAvg
  rw [Coupling.draws_cons_mean,← (draws k μ).mean_const
    (μ.mean fun w => ν.mean fun y => (f 0 w y)^(2*(2*p))),← Weights.mean_add]
  apply (draws k μ).mean_mono
  intro b
  rw [← μ.mean_const (ν.mean fun y => (product (fun a => f a.succ) b y)^(2*(2*p))),
    ← Weights.mean_add]
  refine μ.mean_mono fun w => ?_
  rw [← Weights.mean_add]
  refine ν.mean_mono fun y => ?_
  unfold product
  rw [Fin.prod_univ_succ]
  simp only [Observe.cons,Fin.cons_zero,Fin.cons_succ]
  exact prod_even _ _ _


end Pivot

end Residual

end Subthree.Frob
