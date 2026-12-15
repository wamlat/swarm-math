import Subthree.EvaluationLimit

/-! Suppression of primitive evaluations whenever the even moments
of the product kernel grow more slowly than the factorial gain. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

open Overlaps
variable {W : ℕ → Type} [∀ i, Fintype (W i)]
  (μ : ∀ i, Weights (W i)) (T : ∀ i, W i → Vec (I i))
variable (X : ∀ i, W i → A → Vec (I i))

def Growth (b : ℝ) := ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ s : ℕ in atTop,
  limit (fun i => gramMoment (μ i) (T i) (2*s)) ≤ (M * (s:ℝ)^b)^s

def Vanish := ∀ z : Seq (Slots A I), Primitive (image z) → second μ (tensors X) z = 0

variable {μ X}

theorem suppress [Nonempty A] (h : HasMoments μ (tensors X)) {b : ℝ}
    (hg : Growth μ (tensors X) b) (hb : b < ↑(2*(Fintype.card A - 1) : ℕ)) :
    Vanish μ X := by
  intro z hz
  by_cases h0 : image z = 0
  · exact h.second_zero h0
  obtain ⟨M,hM,hg⟩ := hg
  let c := ‖image z‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr h0)
  have hv : Primitive (image (c • z)) := by rw [Ultra.image_smul]; exact hz.smul _
  have hu : ‖image (c • z)‖ = 1 := by
    rw [Ultra.image_smul,norm_smul,Real.norm_of_nonneg hc.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)
  have hs : second μ (tensors X) (c • z) = 0 :=
    factorial_zero hb hM (hg.mono fun s hs => (hv.slot hu h s).trans hs)
  rw [h.second_smul] at hs
  exact (mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ hc.ne')

end Tensor
end Subthree.Frob
