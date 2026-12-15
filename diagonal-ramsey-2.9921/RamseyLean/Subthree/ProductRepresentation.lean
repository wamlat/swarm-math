import Subthree.TensorSuccessor

/-! Represent products of linear evaluations on a tensor power, starting with the empty product. -/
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

variable [Fintype I] [Fintype K] {E : ∀ B : Finset A, Matrix (Key B I) K ℝ}
  {w : Finset A → ℝ} {D : Finset A} {i j : A}

def emptyMap (A I K : Type) : Matrix (Key (∅ : Finset A) I) (Fin 0 → K) ℝ :=
  Matrix.of fun _ _ => 1

omit [DecidableEq A] [Fintype A] [Nonempty I] in
lemma empty_op (A I K : Type) [Fintype I] [Fintype K] :
    Op (emptyMap A I K) 1 := by
  have hh : ‖emptyMap A I K‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,norm_square]
    simp [emptyMap,Key]
  intro L _ X
  simpa only [hh] using Tensor.op_of_frob (emptyMap A I K) X

omit [DecidableEq A] [Fintype A] [Fintype I] [Nonempty I] in
lemma empty_apply (x : A → I) (z : Vec K) :
    (emptyMap A I K*tensorPower 0 z) (pick ∅ x) () = 1 := by
  simp [emptyMap,Matrix.mul_apply,tensorPower,word,Tensor.vec]

def Represents (E : ∀ B : Finset A, Matrix (Key B I) K ℝ) (R : Finset (Finset A))
    (S : Finset A) (n : ℕ) (r : ℝ) :=
  ∃ L : Matrix (Key S I) (Fin n → K) ℝ, Op L r ∧
    ∀ (x : A → I) (z : Vec K), (L*tensorPower n z) (pick S x) () =
      ∏ B ∈ R, (E B*z) (pick B x) ()

end Slots

end Subthree.Frob
