import Subthree.ChaosMixedVector

/-! Operator bound for a mixed term under the cell's Gaussian law, uniform in the two dimensions. -/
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

lemma root_scaled (a : A) :
    U.referenceRoot a * (U.referenceRoot a)ᵀ = scaledCov (U.p a) (U.q a) m := by
  simp only [referenceRoot,scaledCov,diagonalMap,Matrix.fromBlocks_transpose,
    Matrix.transpose_zero,Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
    zero_add,add_zero,projection_scale (U.p_proj a) (sqrt_nonneg _),
    projection_scale (U.q_proj a) U.size.le]

def mixed (p q : ℕ) (a : A) := mixedVector p q (U.p a) (U.q a) m

lemma mixed_second (p q : ℕ) (a : A) :
    U.referenceSecond a (U.mixed p q a) =
      selectedMoment (Chaos.coordinates (p := p) (q := q)) (scaledCov (U.p a) (U.q a) m) := by
  ext i j
  simp only [referenceSecond,Matrix.of_apply,mixed,mixed_entry,referenceSample]
  exact (wick_cross (U.referenceRoot a) (U.root_scaled a) (Chaos.coordinates i) (Chaos.coordinates j)).2

theorem mixed_op (p q : ℕ) (a : A) :
    U.referenceOp a (U.mixed p q a) (crossCount (Indices p q)) := by
  unfold referenceOp
  rw [mixed_second]
  intro _ _ X
  exact wick_operator coordinates_inj (scaledCov_symm (U.p_proj a) (U.q_proj a) m)
    (diagonal_op (U.p_proj a).bound (U.q_proj a).bound zero_le_one)
    (scale_kernel U.size (U.p a) (U.q a)) X

end Coordinates

end Subthree.Frob.Residual.Retain
