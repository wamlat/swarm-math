import Subthree.CorrectionEnvelope

/-! Extend a map on one tensor factor by the identity on the other. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

open Residual.Localize
variable {P Q : Matrix I I ℝ}

variable [DecidableEq J]

def stretch (e : I × J ≃ K) (P : Matrix I I ℝ) : Matrix K K ℝ :=
  relabel (Quad.kron P (1 : Matrix J J ℝ)) e e

lemma stretch_op (e : I × J ≃ K) (hp : Op P 1) : Op (stretch e P) 1 := by
  have he : Op (1 : Matrix J J ℝ) 1 := by
    intro L _ X
    rw [Matrix.one_mul,one_mul]
  have hh : Op (Quad.kron P (1 : Matrix J J ℝ)) 1 := by
    intro L _ X
    simpa only [one_mul] using Quad.kron_op hp he zero_le_one zero_le_one X
  intro L _ X
  exact relabel_op hh zero_le_one e e X

omit [Fintype I] [Fintype J] [Fintype K] in
lemma stretch_entry (e : I × J ≃ K) (P : Matrix I I ℝ) (i a : I) (j b : J) :
    stretch e P (e (i,j)) (e (a,b)) = P i a * (if j = b then 1 else 0) := by
  rw [stretch,relabel,Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  change P i a * (1 : Matrix J J ℝ) j b = _
  rw [Matrix.one_apply]

lemma stretch_box (e : I × J ≃ K) (P : Matrix I I ℝ) (u : Vec I) (v : Vec J) :
    stretch e P*Tensor.box e u v = Tensor.box e (P*u) v := by
  ext k w
  cases w
  obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective k
  rw [Matrix.mul_apply,← e.sum_comp,Fintype.sum_prod_type]
  simp only [stretch_entry,Tensor.box,Tensor.vec,Matrix.of_apply,Equiv.symm_apply_apply,
    ite_mul,mul_ite,mul_zero,mul_one,zero_mul,sum_ite_eq,mem_univ,ite_true,
    Matrix.mul_apply,sum_mul,mul_assoc]

end Slots

end Subthree.Frob
