import Subthree.FiniteTransfer

/-! Choose the cutoff and the spectral threshold before choosing
the power. Pad the approximating list in the original coefficient slots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Signs
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {R : W → V → ℝ} {X : Matrix W I ℝ}
  {s a b c d u η : ℝ}
variable {f : W → I → ℝ} {n k : ℕ} {C : ℝ}
variable {B : ℝ} {g : V → I → ℝ}
variable {δ M : ℝ}

theorem transfer_accuracy (k : ℕ) (b B C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ a : ℝ, 0 < δ ∧ 2*δ ≤ 1 ∧ 0 < a ∧
      ∀ᶠ n in atTop, transferError n k b B C δ a ≤ ε := by
  have hl := ((small_limit k k b B).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually (gt_mem_nhds (half_pos he))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    (ge_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hp',hu'⟩ := (hl.and (hp.and hu)).exists
  have hs := ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).const_div_atTop
    (massBound k C)).const_mul (4*B)
  rw [mul_zero] at hs
  obtain ⟨a,ha,hq⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hs.eventually (gt_mem_nhds (half_pos he)))).exists
  refine ⟨t/2,a,half_pos hp',by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)],ha,?_⟩
  simp only [transferError,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact ((sharp_limit k k b B C C t).add_const (4*B*(massBound k C/a^2))).eventually
    (ge_mem_nhds (by linarith only [ht,hq]))

namespace Padded
variable [DecidableEq J] {A : Matrix W J ℝ}

theorem Form.transfer (hA : Form μ A n k C) (ht : TransferTest μ ν R b B)
    (h : Bounds ν μ (Weighted.flip R) n b d)
    (ha : 0 < a) (hδ : 0 < δ) (hd : 2*δ ≤ 1) :
    ∃ Y : Matrix V J ℝ,
      Form ν Y n (responseWidth k a (δ^2)⁻¹ d) (responseConstant B a (δ^2)⁻¹ d) ∧
      (n:ℝ)⁻¹ * ‖(encode μ ν R)ᵀ * A - (-(d*C)) • Y‖^2 ≤ transferError n k b B C δ a := by
  obtain ⟨I,_,e,f,hf,rfl⟩ := hA
  obtain ⟨g,hg,he⟩ := finite_transfer ht h hf ha hδ hd
  refine ⟨_,⟨I,_,e,g,hg,rfl⟩,?_⟩
  rw [← Matrix.mul_assoc,← Matrix.smul_mul,← Matrix.sub_mul,preserve]
  exact he

end Padded
end Subthree.Frob
