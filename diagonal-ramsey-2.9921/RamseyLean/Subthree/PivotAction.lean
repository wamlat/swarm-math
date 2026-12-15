import Subthree.PivotInvisible

/-! An invisible term disappears in Frobenius norm after applying a graph operator. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Pivot
open Retain
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {x z : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
  {X Y : ∀ i, Matrix (I i) (J i) ℝ} {Z : ∀ i, Matrix (J i) (K i) ℝ}
  {B C M ε δ a b : ℝ}

lemma SmallOp.add (h : SmallOp X) (g : SmallOp Y) :
    SmallOp (fun i => X i + Y i) := by
  intro ε he
  have hp : 0 < ε/2 := by positivity
  filter_upwards [h _ hp,g _ hp] with i hi hi'
  intro _ _ D
  simpa only [add_halves] using Op.add hi hi' D

lemma SmallOp.transpose (h : SmallOp X) : SmallOp (fun i => (X i)ᵀ) := by
  intro ε he
  filter_upwards [h _ he] with i hi
  exact Op.transpose hi he.le

lemma Invisible.action (h : Invisible n X) (hb : 0 < B)
    (hz : ∀ᶠ i in U, Op (Z i) B ∧ ‖Z i‖ ≤ B * n i) :
    Tendsto (fun i => ‖X i * Z i‖) U (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hh : 0 < (ε/2)^2/B^2 := by positivity
  filter_upwards [h _ hh,hz] with i hi hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply le_of_sq_le_sq _ (by positivity)
  have hu := pow_le_pow_left₀ (norm_nonneg _) hs.2 2
  rw [mul_pow] at hu
  exact (Top.right_test hi hb hs.1 hu).trans_eq (mul_div_cancel₀ _ (by positivity))

lemma Invisible.gram (hf : Tendsto (fun i => (n i:ℝ) * ‖(X i)ᵀ * X i‖) U (𝓝 0)) :
    Invisible n X := by
  apply Invisible.mono hf
  filter_upwards with i
  exact Top.of_gram _ (Nat.cast_nonneg _)

def Fourth (μ : ∀ i, Weights (W i)) (n : ℕ → ℕ) (x : ∀ i, W i → Vec (I i)) :=
  Tendsto (fun i => (n i:ℝ)^2 * gramMoment (μ i) (x i) 4) U (𝓝 0)

def MomentBound (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i)) (p : ℕ) :=
  Bounded fun i => (μ i).mean fun w => ‖x i w‖^p

def Columns (μ : ∀ i, Weights (W i)) (n : ℕ → ℕ) (x : ∀ i, W i → Vec (I i)) :=
  Invisible n fun i => analysis (μ i) (x i)


end Pivot

end Residual

end Subthree.Frob
