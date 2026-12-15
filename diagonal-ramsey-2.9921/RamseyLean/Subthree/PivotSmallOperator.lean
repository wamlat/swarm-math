import Subthree.PivotLinearPair

/-! The scalar fourth Gram moment controls the operator norm, including after lifting to independent rows. -/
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

lemma fourth_control {A D : Type} [Fintype A] [Fintype D] (ρ : Weights A) (u : A → Vec D) :
    ‖(analysis ρ u)ᵀ * analysis ρ u‖^4 ≤ gramMoment ρ u 4 := by
  rw [show 4 = 2*2 by decide,pow_mul,gram_of_kernel,gramMoment,← Wick.squared_mean,
    ← Wick.squared_mean]
  simp_rw [pow_mul]
  exact Mixed.sq_mean _ _

lemma Fourth.op (hx : Fourth μ n x) (hn : Tendsto n U atTop) :
    SmallOp (fun i => analysis (μ i) (x i)) := by
  intro ε he
  unfold Fourth at hx
  filter_upwards [hx.eventually (gt_mem_nhds (show 0 < (ε^2)^4 by positivity)),
    hn.eventually (eventually_ge_atTop 1)] with i hi hp
  have hh : 1 ≤ (n i : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hp)
  have hu : ‖(analysis (μ i) (x i))ᵀ * analysis (μ i) (x i)‖ ≤ ε^2 := by
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
      ((fourth_control _ _).trans ((le_mul_of_one_le_left (Slots.gram_nonneg _ _ _) hh).trans hi.le))
  intro _ _ D
  have ha := Op.of_gram (A := analysis (μ i) (x i)) (sq_nonneg ε)
    (Op.weaken (op_of_frob _) hu) D
  rwa [Real.sqrt_sq he.le] at ha

lemma Fourth.corrected (hx : Fourth μ n x) (hn : Tendsto n U atTop)
    (he : Columns μ n (fun i w => z i w - x i w)) :
    SmallOp (fun i => analysis (μ i) (z i)) := by
  have hc := Invisible.small_op hn he
  have ho := hc.add (hx.op hn)
  simpa only [analysis_sub,sub_add_cancel] using ho


end Pivot

end Residual

end Subthree.Frob
