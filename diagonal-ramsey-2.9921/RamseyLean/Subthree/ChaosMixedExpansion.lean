import Subthree.ChaosWickExpansion

/-! A common expansion bound in all cells at all sufficiently large graph sizes. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}
open Localize (whitening retained white_covariance whitening_op Isotropic multiplier)
variable [DecidableEq W] [DecidableEq I] [DecidableEq J]
variable {m k l : ℕ} {D : Split μ A}
namespace Coordinates
variable (U : Coordinates D y z m δ)
variable {d p q : ℕ}
  {x : V → Vec J} {T : V → Vec (I × I)} {Y : V → Vec (Fin d → I ⊕ J)}
open FactorTerm
open MeasureTheory Regular
variable {L N S T' : Type} [Fintype L] [Fintype N] [Fintype S] [Fintype T']
  {a : A} {e : ℕ} {c : ℝ} {ds : S → ℕ} {es : T' → ℕ}
  {f : Vec (I ⊕ J) → Vec L} {g : Vec (I ⊕ J) → Vec N}
variable {q : ℕ}
open Chaos

lemma mixed_expansion (p q : ℕ) (hy : ∀ w, ‖y w‖^2 ≤ b * √(m:ℝ))
    (hz : ∀ w, ‖z w‖^2 ≤ C * (m:ℝ)) (a : A) :
    Expansion (degrees (A := Indices p q)) (cost (Indices p q) (√(b/δ + C/δ)))
      (U.mixed p q a) := by
  have h : ‖pairTensor (scaledCov (U.p a) (U.q a) m)‖ ≤ √(b/δ + C/δ) :=
    U.model_size hy hz a
  have ht := (wick_expansion (Indices p q) h).post zero_le_one
    (Chaos.select_op (coordinates_inj (I := I) (J := J) (p := p) (q := q)))
  rw [one_mul] at ht
  exact ht

end Coordinates

end Subthree.Frob.Residual.Retain
