import Subthree.LikelihoodCost

/-! An additive penalty c per unit of test mass gives the fixed
charge exp(-c). This lets us sum over all column size classes. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset
variable {W V Z I : Type} [Fintype W] [Fintype V] [Fintype Z] [Fintype I]
  {μ : Weights W} {ν : Weights V} {γ : Weights Z} {L : W → V → ℝ}
  {f : W → ℝ} {g : V → ℝ} {b : ℝ}
variable {σ : Weights W} {u v : Z → ℝ} {r t c : ℝ}
variable {a : W → Z → ℝ} {d : V → Z → ℝ}

theorem ProductBound.penalty (h : ProductBound μ ν L b) (γ : Weights Z)
    (ha : ∀ i z, 0 ≤ a i z) (hd : ∀ y z, 0 ≤ d y z) (c : ℝ) :
    μ.mean (fun i => ν.mean (fun y => L i y * γ.mean (fun z => a i z * d y z))) ≤
      b * (exp (-c) + μ.mean (fun i => ν.mean (fun y =>
        γ.mean (fun z => xlog (a i z * d y z)) + c * γ.mean (fun z => a i z * d y z)))) := by
  have hb := γ.mean_mono (fun z => h.line (fun i => ha i z) (fun y => hd y z) (-c))
  rw [Weights.mean_scale,Weights.mean_sub,Weights.mean_add,Weights.mean_const,Weights.mean_scale,
    average_aux μ ν γ (fun i y z => L i y * (a i z * d y z)),
    average_aux μ ν γ (fun i y z => xlog (a i z * d y z)),
    average_aux μ ν γ (fun i y z => a i z * d y z)] at hb
  simp only [Weights.mean_scale,neg_mul,sub_neg_eq_add,add_assoc] at hb
  simpa only [Weights.mean_add,Weights.mean_scale] using hb

lemma likelihood_average (hs : AC σ μ) (T : W → ℝ) (c : ℝ) :
    μ.mean (fun i => 2*xlog (likelihood σ μ i) + 2 + likelihood σ μ i * (2*T i+4+2*c)) =
      6 + 2*KL σ μ + 2*σ.mean T + 2*c := by
  rw [Weights.mean_add,Weights.mean_add,Weights.mean_scale,hs.likelihood_cost,
    Weights.mean_const,hs.change_mean,Weights.mean_add,Weights.mean_add,
    Weights.mean_scale,Weights.mean_const,Weights.mean_const]
  ring

end Subthree.Ent
