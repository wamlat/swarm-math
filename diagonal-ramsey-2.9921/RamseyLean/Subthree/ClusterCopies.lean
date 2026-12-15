import Subthree.ClusterAlmostSure

/-! Replacing a position by a fixed finite number of copies preserves the list estimates. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

def repeatList (A : Type) (u : W → L → ℝ) (x : W) (t : L × A) := u x t.1

omit [Fintype W] [Fintype L] in
lemma repeat_sum (A : Type) [Fintype A] (u : W → L → ℝ) (x : W) (T : Finset L) :
    partialSum (repeatList A u) (T ×ˢ univ) x = Fintype.card A * partialSum u T x := by
  simp only [partialSum,repeatList,sum_product,sum_const,card_univ,nsmul_eq_mul,mul_sum]

lemma repeat_tails [DecidableEq L] (A : Type) [Fintype A] (hf : Family μ u n k C) :
    smallSums μ (repeatList A u) n (Fintype.card A * C) := by
  intro S hs p hp
  let T := S.image Prod.fst
  have ht : T.card ≤ n := card_image_le.trans hs
  have he : S ⊆ T ×ˢ (univ : Finset A) := fun a ha =>
    mem_product.mpr ⟨mem_image_of_mem _ ha,mem_univ _⟩
  have hh (x : W) : partialSum (repeatList A u) S x ≤ Fintype.card A * partialSum u T x := by
    rw [← repeat_sum]
    exact sum_le_sum_of_subset_of_nonneg he fun _ _ _ => hf.nonneg _ _
  apply (μ.mean_mono fun x => pow_le_pow_left₀
    (ps_nn (f := repeatList A u) (fun _ _ => hf.nonneg _ _) S x) (hh x) p).trans
  simp only [mul_assoc (Fintype.card A:ℝ),mul_pow (Fintype.card A:ℝ),Weights.mean_scale]
  exact mul_le_mul_of_nonneg_left (hf.tails T ht p hp) (by positivity)

end Subthree.Labels
