import Subthree.CoarseLabels

/-! A uniform approximation to any fixed accuracy in normalized
Frobenius norm. The chosen degree and sum bounds are independent
of the underlying spaces and of the power. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Labels Observe
open scoped Topology

namespace Mixed
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {f : W → L → ℝ} {g : V → L → ℝ}
  {n k m : ℕ} {C D τ : ℝ}

open Rates

def price (n k : ℕ) (C s δ : ℝ) :=
  3*(Residual.bound n k C (penalty n) s/(n:ℝ)^2 +
    6*jointCost k C C*δ*Labels.ell δ + C*δ/n)

lemma price_limit (k : ℕ) (C δ : ℝ) {b : ℕ → ℝ} (hb : Slow b) :
    Tendsto (fun n => price n k C (b n) δ) atTop (𝓝 (3*(6*jointCost k C C*δ*Labels.ell δ))) := by
  have h₁ := (residual_limit k C hb).zero
  have h₂ := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (C*δ)
  simpa only [price,zero_add,add_zero] using
    (((h₁.add_const (6*jointCost k C C*δ*Labels.ell δ)).add h₂).const_mul 3)

lemma bound_mono (hk : 0 < k) (hc : 0 < C) (τ : ℝ) {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    Residual.bound n k C τ a ≤ Residual.bound n k C τ b := by
  have h₁ := speed_pos hc
  have h₂ := speed_pos (by positivity : 0 < k*C)
  have h₃ := log_nn n
  unfold Residual.bound lengthBound shortCost
  gcongr

variable [DecidableEq W] [DecidableEq L] {z r : W → W}

theorem finite_sparse (hf : Family μ f n k C) (ha : Accurate μ f n k C (penalty n) r z)
    {δ b : ℝ} (ho : cutoff C C n ≤ δ) (hu : δ ≤ 1) (hb : size r ≤ b) :
    ∃ R : L → L → ℝ, Sparse R δ (Labels.height C C * Labels.ell δ) C ∧
      sumSq (fun l q => joint μ n (residual μ z f) (residual μ z f) l q - R l q) / (n:ℝ)^2 ≤
        price n k C b δ := by
  let S := joint μ n f f
  let T := joint μ n (estimates μ z f) (estimates μ z f)
  have hn : 0 < (n:ℝ) := by exact_mod_cast hf.power
  have hd := (cutoff_pos hf.constant hf.constant hf.power).trans_le ho
  obtain ⟨_,_,hm,ht⟩ := hf.degree_estimates hf ho hu
  refine ⟨_,sparse hf.constant (fun l q => (hf.joint_bound hf l q).2) hd ht,?_⟩
  rw [joint_residual]
  apply (div_le_div_of_nonneg_right (low_error S T _ ho ht) (sq_nonneg _)).trans
  rw [mul_div_assoc,add_div,add_div,price]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add
  · exact add_le_add (div_le_div_of_nonneg_right
      ((Residual.accurate hf ha).trans (bound_mono hf.width hf.constant _ hb _)) (sq_nonneg _)) hm
  exact le_of_eq (by field_simp)

theorem fixed_accuracy (k : ℕ) (C : ℝ) {b : ℕ → ℝ} (hb : Slow b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ {W L : Type} [Fintype W] [DecidableEq W] [Fintype L]
        [DecidableEq L] {μ : Weights W} {f : W → L → ℝ} {r z : W → W},
        Family μ f n k C → Accurate μ f n k C (penalty n) r z → size r ≤ b n →
        ∃ R : L → L → ℝ, Sparse R δ (Labels.height C C * Labels.ell δ) C ∧
          sumSq (fun l q => joint μ n (residual μ z f) (residual μ z f) l q - R l q) /
            (n:ℝ)^2 < ε := by
  have hz := (energy_limit k C C).const_mul 3
  rw [mul_zero] at hz
  have hsmall := (hz.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
    (gt_mem_nhds he)
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hone : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1 :=
    (ge_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hd,hp,hu⟩ := (hsmall.and (hpos.and hone)).exists
  refine ⟨δ,hp,hu,?_⟩
  filter_upwards [(cutoff_limit C C).eventually (ge_mem_nhds hp),
    (price_limit k C δ hb).eventually (gt_mem_nhds hd)] with n ho ht
  intro W L fw dw fl dl μ f r z hf ha hr
  obtain ⟨R,hR,hq⟩ := finite_sparse hf ha ho hu hr
  exact ⟨R,hR,hq.trans_lt ht⟩

end Mixed
end Subthree
