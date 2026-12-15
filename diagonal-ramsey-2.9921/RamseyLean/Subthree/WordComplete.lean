import Subthree.WordReplace

/-! The allowed and excluded contributions combine to give the full power of a match count. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {V : Type} [Fintype V] {ν : Weights V} {v : V → L → ℝ}
  {m e : ℕ} {D H : ℝ} {G : L → L → Prop}

lemma allowed_add (μ : Weights W) (ν : Weights V) (u : W → L → ℝ) (v : V → L → ℝ)
    (G : L → L → Prop) (d : ℕ) (f : W → ℝ) (g : V → ℝ) :
    Samples.corr μ ν (selectCount u v (allowed G d)) f g +
      Samples.corr μ ν (selectCount u v (omitted G d)) f g =
      Samples.corr μ ν (fun x y => matchesAt u v x y ^ d) f g := by
  simp_rw [← select_all]
  rw [test_formula,test_formula,test_formula]
  exact sum_filter_add_sum_filter_not _ _ _

lemma Family.allow_power (hf : Family μ u n k C) (hg : Family ν v n m D)
    {f : W → ℝ} (h : ∀ x, |f x| ≤ 1) {g : V → ℝ} (h' : ∀ y, |g y| ≤ 1)
    (G : L → L → Prop) (d : ℕ) :
    |Samples.corr μ ν (selectCount u v (allowed G d)) f g -
      Samples.corr μ ν (fun x y => matchesAt u v x y ^ d) f g| ≤
      √(massOf μ u (omitted G d) * momentCap m d D) := by
  rw [← allowed_add μ ν u v G d f g,sub_add_cancel_left,abs_neg]
  exact hf.loss_omitted hg h h' G d

end Subthree.Labels
