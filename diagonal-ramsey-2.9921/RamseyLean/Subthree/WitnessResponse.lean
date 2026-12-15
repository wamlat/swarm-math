import Subthree.WitnessTailLower

/-! Identify the leading deficit with the unrestricted mean of the masked response, to the error of the two cross terms in Section 34. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def response (i : ℕ) (l : Bool) (g : R.Col i → ℝ) :=
  Ent.masked (R.columnWeights l i) ((R.x i).entries l) (R.bias d.j d.t l i) g

def averageResponse (i : ℕ) (l : Bool) (g : R.Col i → ℝ) :=
  (d.σ i).mean fun u => (d.ρ i).mean (d.response i l g u)

def responseError (l : Bool) :=
  R.meanError l d.rowCost (R.chosenRate d.ξ d.exponent)

lemma response_decay (l : Bool) : Rapid (d.responseError l) :=
  R.meanError_rapid l d.rowCost_slow (R.chosenRate_degree _ _)

theorem response_approx (l : Bool) :
    ∀ᶠ i in U, ∀ g, Pattern.UnitTest g →
      |d.averageResponse i l g - d.debt i l g| ≤ d.responseError l (R.pwr i) := by
  filter_upwards [d.ready,R.matrix_input l] with i hi hL g hg
  obtain ⟨w,hw,hh⟩ := d.bias_ratio i l
  have ht (u y) : (R.pwr i:ℝ)*R.bias d.j d.t l i u y = (R.x i).entries l u y * w u := by
    rw [hh,mul_div_cancel₀ _ (R.pwr_pos i).ne',mul_comm]
  have he := (Ent.deletion hL.tests hi.restricted.1 hi.restricted.2 (R.logEnvelope_nn _)
    (fun u y => (hL.size u y).trans (R.logEnvelope_bound i)) hw ht hg).1
  unfold responseError meanError
  rw [le_div_iff₀' (R.pwr_pos i)]
  unfold debt minusD minusB Pattern.negative
  simp only [mul_comm (max (-d.base i l _) 0)]
  exact he


end DeletionWitness

end Subthree.Run
