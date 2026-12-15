import Subthree.LiftedProducts

/-! Compose each product map with the tensor contracted on the remaining slots. -/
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

variable {t : W → Table A I} {z : W → Vec K} {n : ℕ}

variable [Fintype J] {Z : Matrix J (A → I) ℝ}

namespace Lift
variable (L : Lift D i E w)

def term (Z : Matrix J (A → I) ℝ) (m : Move D i) (u : Table A I) :=
  remaining Z (covered m.blocks)ᶜ (expand u (covered m.blocks)ᶜ) * L.mat m

def piece (Z : Matrix J (A → I) ℝ) (m : Move D i) (u : Table A I) :=
  (-1/2 : ℝ) • L.term Z m u

def applied (Z : Matrix J (A → I) ℝ) (u : Table A I) (v : Vec K) :=
  ∑ m : Move D i, L.piece Z m u * tensorPower m.blocks.card v

omit [Fintype J] in
lemma term_entry (h : Encodes t z E w) (Z : Matrix J (A → I) ℝ)
    (m : Move D i) (u v : W) (j : J) :
    (L.term Z m (t v)*tensorPower m.blocks.card (z u-z v)) j () =
      ∑ x : A → I, Z j x *
        ((∏ B ∈ m.blocks, (atCoord (t u) x B - atCoord (t v) x B)) *
          series (atCoord (t v) x) (covered m.blocks)ᶜ) := by
  rw [term,Matrix.mul_assoc,remaining_apply]
  apply sum_congr rfl
  intro x _
  rw [expand_pick,L.apply h,mul_comm (series _ _)]

end Lift

end Slots

end Subthree.Frob
