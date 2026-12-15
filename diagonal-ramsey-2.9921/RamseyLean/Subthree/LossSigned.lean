import Subthree.LossSublists

/-! Uniformity for signed row factors follows by splitting each into positive and negative parts. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  [DecidableEq V] {a : I → Finset V} {b r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {η c : ℝ}

lemma hit_sub_left (μ : Weights W) (f g u : W → I → ℝ) (H : I → W → W → ℝ) :
    onHits μ (f-u) g H = onHits μ f g H - onHits μ u g H := by
  simp only [onHits,Pi.sub_apply,sub_mul,sum_sub_distrib,Weights.mean_sub]

lemma hit_sub_right (μ : Weights W) (f g v : W → I → ℝ) (H : I → W → W → ℝ) :
    onHits μ f (g-v) H = onHits μ f g H - onHits μ f v H := by
  simp only [onHits,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib,Weights.mean_sub]

def positiveRow (u : W → I → ℝ) (i : W) (l : I) := max (u i l) 0

omit [Fintype I] [Fintype W] in
lemma positive_row_le (hu : ∀ i l, |u i l| ≤ f i l) (i : W) (l : I) :
    0 ≤ positiveRow u i l ∧ positiveRow u i l ≤ f i l :=
  ⟨le_max_right _ _,max_le ((le_abs_self _).trans (hu i l)) ((abs_nonneg _).trans (hu i l))⟩

omit [Fintype I] [Fintype W] in
lemma row_parts (u : W → I → ℝ) : u = positiveRow u - positiveRow (-u) := by
  funext i l
  simp only [Pi.sub_apply,positiveRow,Pi.neg_apply]
  rcases le_total 0 (u i l) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

end Subthree.Labels
