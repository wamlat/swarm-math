import Subthree.TransposeFactor

/-! Vanishing of the commutator for a symmetric row operator whose
projection is realized by a right factor. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace RowOp
variable (D : RowOp I n) (E : Projector I)

def Symmetric := ∀ᶠ i in U, (D.T i)ᵀ = D.T i

lemma flip_elem (hd : D.Symmetric) : (flip I I).lift D.elem = D.elem := by
  rw [elem,Maps.lift_image,image_eq]
  apply tendsto_const_nhds.congr'
  filter_upwards [hd] with i hi
  change 0 = dist (((n i:ℝ)⁻¹ • D.T i)ᵀ) ((n i:ℝ)⁻¹ • D.T i)
  rw [Matrix.transpose_smul,hi,dist_self]

lemma flip_action (x : Space (Mats I I)) :
    (flip I I).lift (E.right I x) = E.left I ((flip I I).lift x) := by
  obtain ⟨u,rfl⟩ := representative x
  rw [Projector.right,Projector.left,Maps.lift_image,Maps.lift_image,
    Maps.lift_image,Maps.lift_image]
  apply congrArg Ultra.image
  apply Ultra.Seq.ext
  intro i
  change (u.val i * E.P i)ᵀ = E.P i * (u.val i)ᵀ
  rw [Matrix.transpose_mul,(E.proj i).symm]

theorem both {G : Set (Generator I J n)} (hd : D.Symmetric)
    (h : Generator.target G D = E.right I D.elem) :
    Generator.target G D = E.left I D.elem := by
  rw [← Generator.flip_target G D (D.flip_elem hd),h,flip_action,D.flip_elem hd]

lemma commute (h : E.right I D.elem = E.left I D.elem) :
    Tendsto (fun i => ‖(n i:ℝ)⁻¹ • (D.T i * E.P i - E.P i * D.T i)‖) U (𝓝 0) := by
  rw [elem,Projector.right,Projector.left,Maps.lift_image,Maps.lift_image,image_eq] at h
  apply h.congr'
  refine Eventually.of_forall fun i => ?_
  change dist (((n i:ℝ)⁻¹ • D.T i)*E.P i) (E.P i*((n i:ℝ)⁻¹ • D.T i)) = _
  rw [dist_eq_norm,Matrix.smul_mul,Matrix.mul_smul,← smul_sub]

end RowOp
end Subthree.Frob
