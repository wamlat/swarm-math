import Subthree.ContractionScale

/-! Identify the full contraction with the original output coordinates, with no change in the norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

open Tensor Coupling Overlaps Observe

variable {I J K W V : Type} {x y : A → I}

variable [Fintype A] [Nonempty I]

variable {t : W → Table A I} {n : ℕ}

variable [Fintype I] [Fintype W] {μ : Weights W}

variable [Fintype J] {Z : Matrix J (A → I) ℝ} {c d : ℝ}

def output (Z : Matrix J (A → I) ℝ) : Matrix J (Key (univ : Finset A) I) ℝ :=
  Matrix.of fun j u => Z j ((allKeys A I).symm u)

omit [Fintype J] [Nonempty I] in
lemma output_apply (Z : Matrix J (A → I) ℝ) (v : Vec (Key (univ : Finset A) I)) (j : J) :
    (output Z*v) j () = ∑ x : A → I, Z j x * v (pick univ x) () := by
  rw [Matrix.mul_apply,← (allKeys A I).sum_comp]
  simp only [output,Matrix.of_apply,Equiv.symm_apply_apply]
  rfl

omit [Fintype J] [Fintype I] in
lemma slice_output (Z : Matrix J (A → I) ℝ) (j : J)
    (u : Key (univ : Finset A) I) (v : Key (univ : Finset A)ᶜ I) :
    slice Z univ (j,v) u = output Z j u := by
  have hh : whole univ I (u,v) = (allKeys A I).symm u :=
    (allKeys A I).eq_symm_apply.mpr (whole_left _ _ _)
  rw [slice,Matrix.of_apply,hh]
  rfl

lemma output_norm (Z : Matrix J (A → I) ℝ) (v : Vec (Key (univ : Finset A) I)) :
    ‖output Z*v‖^2 = ‖slice Z univ*v‖^2 := by
  rw [squares,squares,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  have hc : Fintype.card (Key (univ : Finset A)ᶜ I) = 1 := by simp [Key]
  simp only [Matrix.mul_apply,slice_output,sum_const,card_univ,hc,one_smul]

end Slots

end Subthree.Frob
