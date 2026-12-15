import Subthree.LikelihoodPenalty

/-! Localize the likelihood calculation to a single class of columns. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset
variable {W V Z I : Type} [Fintype W] [Fintype V] [Fintype Z] [Fintype I]
  {μ : Weights W} {ν : Weights V} {γ : Weights Z} {L : W → V → ℝ}
  {f : W → ℝ} {g : V → ℝ} {b : ℝ}
variable {σ : Weights W} {u v : Z → ℝ} {r t c : ℝ}
variable {a : W → Z → ℝ} {d : V → Z → ℝ}
variable {T : W → ℝ}

structure RowTilt (γ : Weights Z) (a : W → Z → ℝ) (T : W → ℝ) : Prop where
  nonneg : ∀ i z, 0 ≤ a i z
  mean : ∀ i, γ.mean (a i) = 1
  bound : ∀ i, 0 ≤ T i
  moment : ∀ i, γ.mean (fun z => a i z ^ 2) ≤ exp (T i)

lemma RowTilt.column (h : RowTilt γ a T) (hs : AC σ μ) (hc : 0 ≤ c)
    (h0 : ∀ z, 0 ≤ v z) (h1 : ∀ z, v z ≤ 2) :
    μ.mean (fun i => γ.mean (fun z => xlog (likelihood σ μ i * a i z * v z)) +
      c * γ.mean (fun z => likelihood σ μ i * a i z * v z)) ≤
        6 + 2*KL σ μ + 2*σ.mean T + 2*c := by
  rw [← likelihood_average hs]
  exact μ.mean_mono fun i => likelihood_test (h.nonneg i) (h.mean i) (h.bound i)
    (h.moment i) h0 h1 (likelihood_nn σ μ i) hc

lemma cell_move (hs : AC σ μ) (a : W → Z → ℝ) (v : Z → ℝ) (γ : Weights Z) (f : W → ℝ) :
    μ.mean (fun i => f i * γ.mean (fun z => likelihood σ μ i * a i z * v z)) =
      σ.mean (fun i => f i * γ.mean (fun z => a i z * v z)) := by
  simp only [mul_assoc (likelihood _ _ _),Weights.mean_scale,
    mul_left_comm (f _) (likelihood _ _ _),hs.change_mean]

end Subthree.Ent
