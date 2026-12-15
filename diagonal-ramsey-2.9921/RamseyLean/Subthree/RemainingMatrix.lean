import Subthree.OutputProcess

/-! Contract the fixed slots, leaving a matrix in the varying slots. Its norm is exactly the partial contraction cost. -/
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

def remaining (Z : Matrix J (A → I) ℝ) (S : Finset A) (v : Vec (Key S I)) :
    Matrix J (Key Sᶜ I) ℝ :=
  Matrix.of fun j q => (slice Z S*v) (j,q) ()

lemma remaining_norm (Z : Matrix J (A → I) ℝ) (S : Finset A) (v : Vec (Key S I)) :
    ‖remaining Z S v‖^2 = ‖slice Z S*v‖^2 := by
  rw [norm_square,squares,Fintype.sum_prod_type]
  rfl

omit [Fintype J] in
lemma remaining_apply (Z : Matrix J (A → I) ℝ) (S : Finset A)
    (v : Vec (Key S I)) (u : Vec (Key Sᶜ I)) (j : J) :
    (remaining Z S v*u) j () = ∑ x : A → I, Z j x * (v (pick S x) () * u (pick Sᶜ x) ()) := by
  rw [Matrix.mul_apply,slice_action]
  rfl

lemma remaining_cost (μ : Weights W) (t : W → Table A I) (Z : Matrix J (A → I) ℝ)
    (S : Finset A) (n : ℕ) :
    (draws n μ).mean (fun l => ‖remaining Z S (rows t S n l)‖^2) = multiple μ t Z S n := by
  simp only [multiple,energy,remaining_norm]

end Slots

end Subthree.Frob
