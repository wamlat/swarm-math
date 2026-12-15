import Subthree.DegreeCost

/-! The same lifted polynomial works for all pairs of lists in the coupling. -/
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

def powers (D : Finset A) (i : A) := degrees (fun m : Move D i => m.blocks.card)

def maps (t : W → Table A I) (Z : Matrix J (A → I) ℝ) (n : ℕ) :
    Coupling.Coeff (Fin n → W) K J :=
  collect (fun m : Move D i => m.blocks.card) (fun m l => L.piece Z m (total t l))

lemma powers_bound {p : ℕ} (hp : p ∈ powers D i) : p ≤ Fintype.card A :=
  degree_bound (fun m : Move D i => m.degree.2) hp

omit [Fintype J] in
theorem changes (h : Encodes t z E w) (Z : Matrix J (A → I) ℝ) (n : ℕ) :
    Changes (predictedRows t Z n) (sumVec z) (L.maps t Z n) (powers D i) := by
  intro l r
  rw [maps,powers,variation_collect,variation_collect]
  exact L.exact_difference (h.sum n) Z l r

variable [Fintype W] {μ : Weights W}

lemma maps_bound
    (h : ∀ m, (draws n μ).mean (fun l => ‖L.piece Z m (total t l)‖^2) ≤ a) :
    ∑ p ∈ powers D i, (draws n μ).mean (fun l => ‖L.maps t Z n p l‖^2) ≤
      (Fintype.card (Move D i):ℝ)^2*a :=
  collect_bound (r := fun m : Move D i => m.blocks.card)
    (T := fun m l => L.piece Z m (total t l)) h

end Lift

end Slots

end Subthree.Frob
