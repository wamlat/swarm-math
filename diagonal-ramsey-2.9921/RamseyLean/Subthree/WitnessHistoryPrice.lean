import Subthree.WitnessColumnBill

/-! The entropy price of the chosen pivot cancels its graph density term exactly. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma full_J {z : ℝ} (hz : 0 < z) : Subthree.J z 1 = -log z := by
  have he : 1 + (1-z)/z = z⁻¹ := by field_simp; ring
  rw [Subthree.J,mul_one,one_mul,he,Real.log_inv,sub_self,Real.log_zero]
  ring

def billRate := weightPrice s true * d.pivotJ true + weightPrice s false * d.pivotJ false

lemma price_identity : d.logPrice = d.billRate - histRate P d.j := by
  rw [logPrice,deletedPrice,Real.log_mul (R.edgePrice_pos _).ne' (exp_pos _).ne',
    Real.log_exp,billRate,pivotJ,pivotJ,theta,theta]
  cases d.j
  · simp only [edgePrice,histRate,mixing,Bool.not_false,Bool.false_eq_true,Bool.true_eq_false,
      ↓reduceIte,log_exp,full_J (R.limitingDen_pos false)]
    simp only [limitingDen,weightPrice,Bool.false_eq_true,↓reduceIte]
    ring
  · simp only [edgePrice,histRate,mixing,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,log_exp,full_J (R.limitingDen_pos true)]
    simp only [limitingDen,weightPrice,Bool.false_eq_true,↓reduceIte]
    ring


end DeletionWitness

end Subthree.Run
