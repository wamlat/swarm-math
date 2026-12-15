import Subthree.EnvelopeSum

/-! Subtract the mean before the upper spectral cutoff. This preserves uniform moment bounds. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

def deviation (μ : Weights W) (x : W → Vec I) (i : W) := x i - meanVec μ x

lemma deviation_centered (μ : Weights W) (x : W → Vec I) :
    Centered μ (deviation μ x) := by
  rw [centered_iff]
  intro z
  simp only [deviation,inner_sub_right,Weights.mean_sub,Weights.mean_const,mean_test,sub_self]

lemma deviation_energy (μ : Weights W) (x : W → Vec I) :
    energy μ (deviation μ x) ≤ energy μ x := by
  have he : μ.mean (fun i => ⟪x i,meanVec μ x⟫) = ‖meanVec μ x‖^2 := by
    simp_rw [fun i => real_inner_comm (meanVec μ x) (x i)]
    rw [← mean_test,real_inner_self_eq_norm_sq]
  simp only [energy,deviation,norm_sub_sq_real,Weights.mean_sub,Weights.mean_add,
    Weights.mean_scale,Weights.mean_const,he]
  linarith only [sq_nonneg ‖meanVec μ x‖]

omit [Fintype J] in
lemma deviation_map (μ : Weights W) (x : W → Vec I) (P : Matrix J I ℝ) :
    deviation μ (fun i => P*x i) = fun i => P*deviation μ x i := by
  funext i
  simp only [deviation,meanVec,Matrix.mul_sub,Matrix.mul_sum,Matrix.mul_smul]

def devEnvelope (G : ℕ → ℝ) := sumEnvelope G (fun p => G 1 ^ p)

lemma Envelope.dev (h : Envelope μ x G) : Envelope μ (deviation μ x) (devEnvelope G) := by
  have hm : Envelope μ (fun _ => -meanVec μ x) (fun p => G 1^p) := by
    intro p
    simp only [gramMoment,kernel,inner_neg_left,inner_neg_right,neg_neg,
      real_inner_self_eq_norm_sq,Weights.avg_const]
    exact pow_le_pow_left₀ (sq_nonneg _) h.mean p
  unfold deviation devEnvelope
  simpa only [sub_eq_add_neg] using h.add hm

end Slots

end Subthree.Frob
