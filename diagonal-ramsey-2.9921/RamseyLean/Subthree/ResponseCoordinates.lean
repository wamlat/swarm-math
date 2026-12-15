import Subthree.VectorAccuracy

/-! The symmetric matrix response is the vector output on products of entries of the row array. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b t : ℝ}

variable {x : W → Vec I} {A K n B ε : ℝ}

variable {D H p : ℝ}

variable {c η δ : ℝ}

def entriesOf (x : W → Vec I) (w : W) (j : I × I) := x w j.1 () * x w j.2 ()

omit [DecidableEq I] [Fintype W] in
lemma entries_length (x : W → Vec I) (w : W) :
    Signs.lengthSq (entriesOf x w) = ‖x w‖^4 := by
  unfold Signs.lengthSq entriesOf
  simp only [Fintype.sum_prod_type,mul_pow,← mul_sum,← sum_mul,← squares]
  ring

omit [Fintype V] in
lemma answer_length (μ : Weights W) (L : W → V → ℝ) (x : W → Vec I) (y : V) :
    ‖answer μ L x y‖^2 = Signs.lengthSq (Signs.imageRow μ (Weighted.flip L) (entriesOf x) y) := by
  simp only [answer,norm_neg,norm_square,Quad.cov_entry,Signs.lengthSq,
    Fintype.sum_prod_type,Signs.imageRow,Weighted.flip,entriesOf]

omit [Fintype V] in
lemma cut_bound (T : ∀ y, Cut (answer μ L x y) c) (y : V) :
    ‖answer μ L x y - (T y).P‖^2 ≤
      Signs.lengthSq (Signs.imageRow μ (Weighted.flip L) (entriesOf x) y) := by
  rw [← answer_length]
  exact pow_le_pow_left₀ (norm_nonneg _) (T y).error_le 2

end Normal
end Subthree.Ent
