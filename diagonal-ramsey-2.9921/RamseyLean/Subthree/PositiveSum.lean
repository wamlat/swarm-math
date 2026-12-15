import Subthree.ProjectionSplit

/-! The three positive matrices sum to the original operator on
each finite space. Identify the residual in the limit by subtraction. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (I i)]
namespace IsSplit
variable {E F R : Projector I} {D : RowOp I n}

lemma pieces (h : IsSplit E F R) (hd : D.Positive) (i : ℕ) :
    (hd.piece E).T i + (hd.piece F).T i + (hd.piece R).T i = D.T i := by
  let S := (hd.root i).S
  change S*E.P i*S + S*F.P i*S + S*R.P i*S = _
  rw [← Matrix.add_mul,← Matrix.add_mul,← Matrix.mul_add,← Matrix.mul_add,h.sum,
    Matrix.mul_one]
  exact (hd.root i).square

lemma sum_elem (h : IsSplit E F R) (hd : D.Positive) :
    (hd.piece E).elem + (hd.piece F).elem + (hd.piece R).elem = D.elem := by
  simp only [RowOp.elem,← show ∀ u v : Seq (Mats I I), image (u+v) = image u + image v from
    fun _ _ => map_add (Ultra.quotient _) _ _]
  apply congrArg Ultra.image
  apply Ultra.Seq.ext
  intro i
  change (n i:ℝ)⁻¹ • (hd.piece E).T i + (n i:ℝ)⁻¹ • (hd.piece F).T i +
    (n i:ℝ)⁻¹ • (hd.piece R).T i = (n i:ℝ)⁻¹ • D.T i
  rw [← smul_add,← smul_add,h.pieces hd]

lemma remainder (h : IsSplit E F R) (hd : D.Positive)
    (he : (hd.piece E).elem = E.right I D.elem)
    (hf : (hd.piece F).elem = F.right I D.elem) :
    (hd.piece R).elem = R.right I D.elem := by
  have hs := h.sum_elem hd
  rw [he,hf] at hs
  exact add_left_cancel (hs.trans (h.right_sum D.elem).symm)

end IsSplit

lemma RowOp.Positive.close {D : RowOp I n} (hd : D.Positive) (E : Projector I)
    (he : (hd.piece E).elem = E.right I D.elem) :
    Tendsto (fun i => ‖(n i:ℝ)⁻¹ • ((hd.piece E).T i - D.T i*E.P i)‖) U (𝓝 0) := by
  rw [RowOp.elem,Projector.right,RowOp.elem,Maps.lift_image,image_eq] at he
  apply he.congr'
  refine Eventually.of_forall fun i => ?_
  change dist ((n i:ℝ)⁻¹ • (hd.piece E).T i) (((n i:ℝ)⁻¹ • D.T i)*E.P i) = _
  rw [dist_eq_norm,Matrix.smul_mul,← smul_sub]

end Subthree.Frob
