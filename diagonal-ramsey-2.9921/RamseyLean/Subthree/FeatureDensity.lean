import Subthree.FeatureChange

/-! An inverse row weight on the retained rows is admissible at scale ξ squared. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Features
open _root_.Matrix Rates
variable {I J K W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype W] [Fintype V]
  {μ σ ρ τ : Weights W} {ν γ : Weights V}
  {n : ℕ} {B C D : ℝ} {z : W → Vec I} {x : W → Vec J} {y : W → Vec K}

open Residual.Pivot Ent.Normal
variable {π₀ : Weights W} {γ₀ : Bool → Weights V}
  {P : W → W → ℝ} {H : Bool → W → V → ℝ}
  {Q : W → V → ℝ} {ξ a b : ℝ}

omit [Fintype W] in
lemma Block.change (h : Block z (view ν Q)) (hd : Ent.Density γ ν (log ξ⁻¹))
    (he : 0 < ξ) (hu : ξ ≤ 1) {f : V → ℝ} (hf : ∀ y, |f y| ≤ ξ⁻¹) :
    Tracks z γ (fun v y => f y * Q v y) (ξ^2) := by
  apply h.weighted
  intro y
  have hγ := γ.nonneg y
  have hc := hd.bound y
  rw [Real.exp_log (by positivity),le_inv_mul_iff₀ he] at hc
  have ht : ξ * √(γ.mass y) ≤ √(ν.mass y) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt hγ,pow_two]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right he.le hu) hγ).trans hc
  rw [abs_mul,abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (hf y) (by positivity : 0 ≤ ξ^2 * √(γ.mass y))).trans
  apply le_trans _ ht
  exact le_of_eq (by field_simp)

omit [Fintype W] in
lemma Block.restrict (h : Block z (view ν Q)) (hd : Ent.Density γ ν (log ξ⁻¹))
    (he : 0 < ξ) (hu : ξ ≤ 1) : Tracks z γ Q (ξ^2) := by
  simpa only [one_mul] using h.change hd he hu (f := fun _ => 1) (fun _ => by
    rw [abs_one,inv_eq_one_div]
    exact (one_le_div he).2 hu)

omit [Fintype W] in
lemma Tracks.multiply (h : Tracks z ν Q a) {f : V → ℝ} (hf : ∀ y, |f y| ≤ 1) :
    Tracks z ν (fun v y => f y * Q v y) a := by
  classical
  have he : (fun v => Matrix.diagonal f * (a • view ν Q v)) =
      (fun v => a • view ν (fun v y => f y * Q v y) v) := by
    funext v
    ext y j
    simp only [Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,view,Pivot.scalar,Tensor.vec,
      Matrix.of_apply]
    ring
  unfold Tracks at *
  rw [← he]
  exact h.map (Op.diag zero_le_one hf)


end Features

end Subthree
