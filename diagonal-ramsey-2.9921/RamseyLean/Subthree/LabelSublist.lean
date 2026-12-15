import Subthree.AdmissibleLists

/-! Restrict a list to any injectively indexed sublist. All bounds
survive, with the same constants. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {n k m : ℕ} {C D : ℝ}

variable {A : Matrix I J ℝ} {d : ℕ} {f : W → I → ℝ}

lemma sublist (hf : Family μ f n k C) (u : K ↪ I) :
    Family μ (fun w l => f w (u l)) n k C := by
  classical
  refine ⟨hf.power,hf.width,hf.constant,(Fintype.card_le_of_embedding u).trans hf.size,
    fun w l => hf.nonneg w (u l),fun w l => hf.one w (u l),fun l => hf.rare _,?_,?_⟩
  · intro w
    rw [← sum_map univ u (f w)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => hf.nonneg w l).trans
      (hf.length w)
  intro S hs p hp
  have h := hf.tails (S.map u) (by rwa [card_map]) p hp
  simp only [partialSum,sum_map] at h
  exact h

omit [Fintype W] [Fintype V] in
lemma pair_restrict {X : Matrix W J ℝ} {Y : Matrix V J ℝ}
    (Z : Matrix W K ℝ) (T : Matrix V K ℝ) (u : K ↪ J)
    (hx : ∀ w j, X w (u j) = Z w j) (hy : ∀ v j, Y v (u j) = T v j)
    (hz : ∀ w v j, (∀ l, u l ≠ j) → X w j * Y v j = 0) :
    X * Yᵀ = Z * Tᵀ := by
  ext w v
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  rw [← sum_subset (subset_univ (univ.map u)) ?_,sum_map]
  · exact sum_congr rfl fun j _ => by rw [hx,hy]
  intro j _ hj
  exact hz w v j fun l hl => hj (mem_map.mpr ⟨l,mem_univ _,hl⟩)

end Padded
end Subthree.Frob
