import Subthree.ProjectionData

/-! From the sine test and the adjoint pairing to a single inequality
in the expected projected energy, valid for every row law. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b c : ℝ}
  {a v : I → ℝ} {m : ℕ}
variable {A : W → I → ℝ} {D : V → I → ℝ}
variable {s K : ℝ}

structure Bounds (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (s b K : ℝ) : Prop where
  pos : 0 < K
  product : ProductBound μ ν L b
  cost : b ≤ K
  size : ∀ i y, |L i y| ≤ K*s
  baseline : ∀ {σ : Weights W}, AC σ μ →
    -σ.mean (fun i => ν.mean (L i)) ≤ K*(1+KL σ μ)

theorem Bounds.estimate (h : Bounds μ ν L s b K) (hd : Probe ν D s) (hs : AC σ μ) (θ : ℝ) :
    let H := σ.mean (fun i => lengthSq (imageRow ν L D i))
    θ/2*H ≤ K*(11+3*KL σ μ) + 5*K*θ^2*H := by
  have he := σ.mean_mono (hd.linear h.pos.le h.size θ)
  rw [Weights.mean_scale,Weights.mean_add,Weights.mean_sub,Weights.mean_scale] at he
  have hx := sine_test h.product hs (imageRow ν L D) hd.size θ
  have hn := Ent.nonneg hs
  have hh := σ.mean_nonneg (fun i => length_nn (imageRow ν L D i))
  have hu := hx.trans (mul_le_mul_of_nonneg_right h.cost (by positivity))
  dsimp only
  linarith only [he,hu,h.baseline hs]

lemma solve {x d : ℝ} (hk : 0 < K)
    (h : (20*K)⁻¹/2*x ≤ K*(11+3*d) + 5*K*((20*K)⁻¹)^2*x) (hd : 0 ≤ d) :
    (880*K^2)⁻¹*x ≤ d+1 := by
  field_simp at h ⊢
  linarith only [h,mul_nonneg (sq_nonneg K) hd]

def exponent (K : ℝ) := (880*K^2)⁻¹

theorem Bounds.exponential (h : Bounds μ ν L s b K) (hd : Probe ν D s) :
    μ.mean (fun i => exp (exponent K * lengthSq (imageRow ν L D i))) ≤ exp 1 := by
  apply Ent.dual
  intro σ hs
  rw [Weights.mean_scale]
  exact solve h.pos (h.estimate hd hs _) (Ent.nonneg hs)

end Subthree.Signs
