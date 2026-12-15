import Subthree.LikelihoodReadings

/-! All absolute moments of every fixed Gaussian measurement are bounded independently of dimension. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
open Ent (HasMean)
open Ent.Normal (turn turn_law turn_meas stretch slide surplus gain)
variable {I J K Ω : Type} [Fintype I] [Fintype J] [Fintype K] [MeasurableSpace Ω]
  {μ : Measure Ω} {x r d : ℝ} {a : I → ℝ}
variable {f₁ f₂ : Ω → ℝ} {M N : ℝ}
variable [DecidableEq I] {b : Vec J} {T : Matrix I I ℝ}

lemma reading_continuous (b : Vec J) (T : Matrix I I ℝ) (d : ℕ) :
    Continuous (fun w => reading b T w d) := by
  cases d <;> simp only [reading,centerForm,entries,Matrix.mul_apply,Tensor.vec,Matrix.of_apply] <;>
    fun_prop

def momentLimit (L : ℝ) (d p : ℕ) :=
  (p.factorial:ℝ) / (rate (readSize L d))^p * (2*envelope (readSize L d))

lemma reading_power (hL : 0 ≤ L) (hb : ‖b‖ ≤ L) (ht : ‖T‖ ≤ L) (hs : Tᵀ = T)
    (d p : ℕ) :
    Upper (stdLaw (I ⊕ J)) (fun w => |reading b T w d|^p) (momentLimit L d p) :=
  exp_to_power (reading_continuous b T d).measurable
    (reading_exp hL hb ht hs d) (rate_pos (size_nn hL d)) p

end Chaos

end Subthree.Frob.Residual.Retain
