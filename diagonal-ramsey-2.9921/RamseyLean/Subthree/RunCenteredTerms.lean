import Subthree.LikelihoodMeasured

/-! Peel off one measurement and distribute its two terms over the remaining product. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

variable {D H : Level R.Row}
variable {k l : ℕ} {α : ℝ} {M : Level R.Row} (G : R.MixedHierarchy E Z j α M)
variable {d p q : ℕ}
open FactorTerm

variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)

def distribution (ds : List ℕ) (fs : List FactorTerm) (a : H.Label) :=
  combined (R.pwr i) (linBlock h B a) (quadMatrix h B a) ds fs

lemma distribution_nil (fs : List FactorTerm) :
    distribution h B [] fs = homogeneous h B fs := by
  funext a v w
  simp only [distribution,combined,List.map_nil,List.prod_nil,one_mul,homogeneous]

lemma distribution_zero (ds : List ℕ) (fs : List FactorTerm) :
    distribution h B (0 :: ds) fs = distribution h B ds (linear :: fs) :=
  funext fun _ => combined_zero _ _ _ _ _

lemma distribution_succ (ds : List ℕ) (fs : List FactorTerm) (d : ℕ) :
    distribution h B ((d+1) :: ds) fs =
      distribution h B ds (square d :: fs) - distribution h B ds (trace d :: fs) :=
  funext fun _ => combined_shift _ _ _ _ _ _

end Subthree.Run
