import Subthree.AdmissibleQuadratic

/-! A family of columns satisfying Bessel's inequality can be used
to sum arbitrary tensor products without losing a dimension factor. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
namespace Tensor

variable {A B C D P Q : Type}

def Frame (x : L → Vec I) := ∀ u : Vec I, ∑ l, ⟪x l,u⟫^2 ≤ ‖u‖^2

lemma Frame.norm {x : L → Vec I} (h : Frame x) (l : L) : ‖x l‖ ≤ 1 := by
  have hl := (single_le_sum (f := fun m => ⟪x m,x l⟫^2) (fun _ _ => sq_nonneg _)
    (mem_univ l)).trans (h (x l))
  rw [real_inner_self_eq_norm_sq] at hl
  nlinarith [norm_nonneg (x l),sq_nonneg (‖x l‖-1)]

lemma Frame.op {x : L → Vec I} (h : Frame x) :
    Op (Matrix.of fun l i => x l i ()) 1 := by
  apply Op.of_action zero_le_one
  intro v
  simpa only [entries,squares,vec,Matrix.of_apply,one_pow,one_mul] using h (vec v)

lemma Frame.sum_dyad {x : L → Vec I} (h : Frame x) (y : L → Vec J) :
    ‖∑ l, x l * (y l)ᵀ‖^2 ≤ ∑ l, ‖y l‖^2 := by
  let X : Matrix L I ℝ := Matrix.of fun l i => x l i ()
  let Y : Matrix L J ℝ := Matrix.of fun l j => y l j ()
  have he : ∑ l, x l * (y l)ᵀ = Xᵀ * Y := by
    ext i j
    simp [Matrix.sum_apply,Matrix.mul_apply,X,Y]
  have hb := Op.transpose h.op zero_le_one Y
  rw [one_mul] at hb
  rw [he]
  apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq
  simp only [norm_square,Y,Matrix.of_apply,Fintype.sum_unique]

lemma Frame.sum_boxes {x : L → Vec I} (h : Frame x) (e : I × J ≃ K) (y : L → Vec J) :
    ‖∑ l, box e (x l) (y l)‖^2 ≤ ∑ l, ‖y l‖^2 := by
  have he : flat e (∑ l, box e (x l) (y l)) = ∑ l, x l * (y l)ᵀ := by
    ext i j
    simp [flat,box,vec,Matrix.sum_apply,Matrix.mul_apply]
  rw [← flat_norm e,he]
  exact h.sum_dyad y

end Tensor
end Subthree.Frob
