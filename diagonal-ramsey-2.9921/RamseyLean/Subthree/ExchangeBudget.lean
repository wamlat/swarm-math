import Subthree.MonochromeCost

/-! Bound the sum of all homogeneous coefficient energies in the coupling. -/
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

variable [Fintype J] [Fintype W] {μ : Weights W} {Z : Matrix J (A → I) ℝ}
  {c d H N L₀ : ℝ}

def differencePrice (D : Finset A) (i : A) (c d H a : ℝ) :=
  (Fintype.card (Move D i):ℝ)^2 * movePrice A c d H a

lemma Lift.budget (L : Lift D i E (discount L₀)) (h : Prepared μ t Z b c d)
    (he : Encodes t z E (discount L₀)) (hi : i ∈ D) (hj : j ∉ D)
    (hl : 1 ≤ L₀) (hn : n*L₀ ≤ N) (hb : n*b ≤ 1)
    (hz : ‖Z‖ ≤ H*N) (hc : SmallCuts μ t Z D N L₀ a) :
    ∑ p ∈ Lift.powers D i, (draws n μ).mean (fun l => ‖L.maps t Z n p l‖^2) ≤
      differencePrice D i c d H a * (n*N)/L₀ := by
  have hh (m : Move D i) := (L.piece_bound he Z m μ n).trans
    (h.move_cost hi hj hl hn hb hz hc m)
  exact (L.maps_bound hh).trans_eq (by unfold differencePrice; ring)

def constructionPrice (D : Finset A) (i : A) (H : ℝ) :=
  max H (max (H*H*H + overhead A H H) (differencePrice D i H H H H))

structure RowModel (μ : Weights W) (t : W → Table A I) (Z : Matrix J (A → I) ℝ)
    (D : Finset A) (y : W → Vec J) (z : W → Vec K) (E : ∀ B : Finset A, Matrix (Key B I) K ℝ)
    (N L₀ H : ℝ) : Prop where
  nonneg : 0 ≤ H
  tensor : ‖Z‖ ≤ H*N
  prepared : Prepared μ t Z (L₀/N) H H
  cuts : SmallCuts μ t Z D N L₀ H
  error : energy μ (fun v => y v - finish Z (t v)) ≤ H*N/L₀
  encodes : Encodes t z E (discount L₀)
  centered : Centered μ z
  dimension : (Fintype.card K:ℝ) ≤ H*N^2*L₀^6
  input : energy μ z ≤ H*N

end Slots

end Subthree.Frob
