import Subthree.WordSchwarz

/-! Replacement of the left list by its prediction in the rectangle sum on allowed words. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {V : Type} [Fintype V] {ν : Weights V} {v : V → L → ℝ}
  {m e : ℕ} {D H : ℝ} {G : L → L → Prop}

def permits (μ : Weights W) (u : W → L → ℝ) (n : ℕ) (G : L → L → Prop) :=
  ∀ l q, G l q → apart μ u n l q

lemma permits.subset (h : permits μ u n G) (d : ℕ) :
    allowed G d ⊆ univ.filter (separated (d := d) μ u n) := by
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _,fun i j hij => h _ _ ((mem_filter.mp ha).2 i j hij)⟩

omit [Fintype L] in
lemma corr_swap (μ : Weights W) (ν : Weights V) (u : W → L → ℝ) (v : V → L → ℝ)
    (S : Finset (Fin d → L)) (f : W → ℝ) (g : V → ℝ) :
    Samples.corr μ ν (selectCount u v S) f g = Samples.corr ν μ (selectCount v u S) g f := by
  rw [test_formula,test_formula]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma permits.replace [DecidableEq W] (hp : permits μ u n G)
    (hg : Family ν v n m D) {f : W → ℝ} (h : ∀ x, |f x| ≤ 1)
    {g : V → ℝ} (h' : ∀ y, |g y| ≤ 1) {z : W → W} (hz : Known z f) (d : ℕ) :
    |Samples.corr μ ν (selectCount u v (allowed G d)) f g -
      Samples.corr μ ν (selectCount (estimates μ z u) v (allowed G d)) f g| ≤
      √(tvSquare μ z u n d * momentCap m d D) := by
  rw [test_formula,test_formula,← sum_sub_distrib]
  simp only [← sub_mul]
  apply word_pairing hg h'
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (hp.subset d) fun _ _ _ => sq_nonneg _)
  exact sum_le_sum fun a _ => (sq_abs _).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) (tested_gap μ u hz h a) _)

end Subthree.Labels
