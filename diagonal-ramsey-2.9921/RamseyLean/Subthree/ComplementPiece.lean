import Subthree.TransferResidual

/-! A concrete realization of the complementary positive operator
by the complementary orthogonal projection. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (I i)]

def Projector.complement (E : Projector I) : Projector I :=
  ⟨fun i => 1-E.P i,fun i => (E.proj i).compl⟩

namespace RowOp.Positive
variable {D : RowOp I n} (hp : D.Positive) (E : Projector I)

lemma complement_matrix (i : ℕ) :
    (hp.piece E.complement).T i = D.T i - (hp.piece E).T i := by
  let S := (hp.root i).S
  change S*(1-E.P i)*S = D.T i - S*E.P i*S
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,(hp.root i).square]

lemma complement_elem : (hp.piece E.complement).elem = D.elem - (hp.piece E).elem := by
  simp only [RowOp.elem,← show ∀ u v : Seq (Mats I I), image (u-v) = image u - image v from
    fun _ _ => map_sub (Ultra.quotient _) _ _]
  apply congrArg Ultra.image
  apply Ultra.Seq.ext
  intro i
  change (n i:ℝ)⁻¹ • (hp.piece E.complement).T i =
    (n i:ℝ)⁻¹ • D.T i - (n i:ℝ)⁻¹ • (hp.piece E).T i
  rw [hp.complement_matrix E,smul_sub]

lemma complement_dom {B : Multiplier I K}
    (h : ∀ᶠ i in U, D.T i = B.T i * (B.T i)ᵀ) :
    (hp.piece E.complement).Dominated B := by
  filter_upwards [h] with i hi
  rw [← hi,hp.complement_matrix E,sub_sub_cancel]
  exact hp.piece_pos E i

lemma complement_orthogonal {G : Set (Generator I J n)}
    (h : (hp.piece E).elem = Generator.target G D) :
    (hp.piece E.complement).elem ∈ (Generator.generated G)ᗮ := by
  rw [hp.complement_elem E,h,Submodule.mem_orthogonal']
  exact fun _ hx => Submodule.starProjection_inner_eq_zero _ _ hx

end RowOp.Positive
end Subthree.Frob
