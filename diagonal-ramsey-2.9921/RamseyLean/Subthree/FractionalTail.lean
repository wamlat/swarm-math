import Subthree.TopScores

/-! Extend exponential bounds for integral sets of labels to all
fractional choices of the same total size by one supporting line. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Weighted Finset

namespace Labels
variable {W V I : Type} [Fintype W] [Fintype V] [DecidableEq I]
  {μ : Weights W} {ν : Weights V} {n k : ℕ} {C : ℝ}
  {f : W → I → ℝ} {g : V → I → ℝ}

omit [DecidableEq I] in
lemma exp_tangent (x y : ℝ) : exp x + (y-x)*exp x ≤ exp y := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (exp_pos x).le
  rw [← Real.exp_add,sub_add_cancel,add_mul,one_mul,add_comm] at h
  exact h

omit [DecidableEq I] in
lemma mean_fin (μ : Weights W) (T : Finset I) (z : W → I → ℝ) :
    μ.mean (fun i => ∑ l ∈ T, z i l) = ∑ l ∈ T, μ.mean (fun i => z i l) := by
  simp only [Weights.mean,mul_sum]
  exact sum_comm

def partialSum (f : W → I → ℝ) (T : Finset I) (i : W) := ∑ l ∈ T, f i l

variable [Fintype I]

def linear (f : W → I → ℝ) (z : I → ℝ) (i : W) := ∑ l, z l*f i l

omit [DecidableEq I] in
lemma mean_linear (μ : Weights W) (f : W → I → ℝ) (z : I → ℝ) (g : W → ℝ) :
    μ.mean (fun i => linear f z i * g i) =
      ∑ l, z l * μ.mean (fun i => f i l * g i) := by
  simp only [linear,sum_mul,mul_assoc,mean_fin,Weights.mean_scale]

omit [DecidableEq I] [Fintype I] in
lemma mean_partial (μ : Weights W) (f : W → I → ℝ) (T : Finset I) (g : W → ℝ) :
    μ.mean (fun i => partialSum f T i * g i) =
      ∑ l ∈ T, μ.mean (fun i => f i l * g i) := by
  simp only [partialSum,sum_mul,mean_fin]

lemma fractional (hf : ∀ i l, 0 ≤ f i l) (z : I → ℝ)
    (hz : ∀ l, 0 ≤ z l) (h1 : ∀ l, z l ≤ 1)
    {m : ℕ} (hm : 0 < m) (hs : ∑ l, z l ≤ m) {c : ℝ} (hc : 0 < c)
    (h : ∀ T : Finset I, T.card ≤ m → μ.mean (fun i => exp (c*partialSum f T i)) ≤ C) :
    μ.mean (fun i => exp (c*linear f z i)) ≤ C := by
  let g i := exp (c*linear f z i)
  let q l := μ.mean (fun i => f i l*g i)
  have hq (l) : 0 ≤ q l := μ.mean_nonneg fun i => mul_nonneg (hf i l) (exp_pos _).le
  obtain ⟨T,ht,hl⟩ := round q z hq hz h1 hm hs
  apply le_trans _ (h T ht)
  apply le_trans _ (μ.mean_mono (fun i => exp_tangent (c*linear f z i) (c*partialSum f T i)))
  rw [Weights.mean_add]
  apply le_add_of_nonneg_right
  simp only [sub_mul,mul_assoc,Weights.mean_sub,Weights.mean_scale,mean_linear,mean_partial]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hl hc.le)

end Labels
end Subthree
