import Subthree.LoebScalarNormal

/-! Every real linear combination of a finite subfamily has a centred Gaussian law. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {J Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {H : J → Ω → ℝ}
  [Fintype A] [DecidableEq A] [Fintype B]
variable (c : B → ℝ) (j : B → J)

open ProbabilityTheory

lemma MomentLaw.entry_int (h : MomentLaw ν H) (i : J) : Integrable (H i) ν := by
  have he : monomial H (fun _ : Unit => i) = H i := by funext ω; simp [monomial]
  rw [← he]
  exact h.integrable _

theorem GaussianMoments.linear_zero (h : GaussianMoments ν H) :
    (∫ ω, linear c j H ω ∂ν) = 0 := by
  unfold linear
  rw [integral_finsetSum _ fun i _ => (h.toMomentLaw.entry_int (j i)).const_mul (c i)]
  simp only [integral_const_mul,h.mean,mul_zero,sum_const_zero]

def JointNormal (ν : Measure Ω) (H : J → Ω → ℝ) :=
  ∀ (B : Type) [Fintype B] (c : B → ℝ) (j : B → J),
    ν.map (linear c j H) = gaussianReal 0 (∫ ω, linear c j H ω ^ 2 ∂ν).toNNReal

theorem GaussianMoments.normal [IsProbabilityMeasure ν] (h : GaussianMoments ν H) :
    JointNormal ν H := by
  intro B _ c j
  exact scalar_normal (h.toMomentLaw.linear_int c j) (h.linear_zero c j) (h.step c j)

end Subthree.Frob.Loeb
