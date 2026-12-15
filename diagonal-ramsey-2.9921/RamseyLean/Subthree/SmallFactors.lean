import Subthree.StableProduct

/-! A product with small factors pairs to zero against every bounded
operator in the limiting space. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma factor_bound (T : Matrix I J ℝ) (S : Matrix K J ℝ) {A : Matrix I K ℝ}
    {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (ha : Op A (c/t)) :
    |⟪A,T*Sᵀ⟫| ≤ c * (‖T‖^2/t + ‖S‖^2/t) := by
  rw [real_inner_comm,move_right,Matrix.transpose_transpose,← Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (ha S)
    (norm_nonneg _)).trans ?_)
  have he : ‖T‖*‖S‖ ≤ ‖T‖^2 + ‖S‖^2 :=
    by nlinarith only [sq_nonneg (‖T‖-‖S‖),sq_nonneg (‖T‖+‖S‖)]
  calc
    _ = c * ((‖T‖*‖S‖)/t) := by ring
    _ ≤ _ := by rw [← add_div]; gcongr

end Subthree.Frob
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

def Small (n : ℕ → ℕ) (T : ∀ i, Mats I J i) :=
  Tendsto (fun i => ‖T i‖^2/(n i:ℝ)) U (𝓝 0)

theorem small_product {T : ∀ i, Mats I J i} {S : ∀ i, Mats K J i}
    (ht : Small n T) (hs : Small n S) (x : Seq (Mats I K))
    (hx : ∀ᶠ i in U, x.val i = product T S i) :
    project n (image x) = 0 := by
  apply project_zero
  rintro _ ⟨c,hc,y,rfl,hy⟩
  have he := ((show Tendsto _ _ _ from ht).add hs).const_mul c
  rw [add_zero,mul_zero] at he
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_tendsto_of_tendsto (image_inner y x).abs he
  filter_upwards [hy,hx] with i hi hi'
  rw [hi']
  exact factor_bound _ _ hc (Nat.cast_nonneg _) hi

end Subthree.Frob
