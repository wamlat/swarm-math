import Subthree.PatternSwitch

/-! The constant part of a normalized column pays only for the negative part of the average signed entry. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Pattern
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t : ℝ}

def raw (σ : Weights W) (L : W → V → ℝ) (y : V) := σ.mean fun i => L i y

def negative (σ : Weights W) (L : W → V → ℝ) (y : V) := max (-raw σ L y) 0

def test (σ : Weights W) (ν : Weights V) (L : W → V → ℝ) (g : V → ℝ) (X : W → V → ℝ) :=
  ν.mean fun y => g y * σ.mean fun i => L i y * X i y

lemma test_value (σ : Weights W) (ν : Weights V) (L : W → V → ℝ) (g : V → ℝ) (X : W → V → ℝ) :
    test σ ν L g X = Sampling.value σ ν (Sampling.weight L (fun _ => 1) g) X := by
  unfold test Sampling.value Sampling.weight
  rw [σ.mean_comm ν]
  simp only [one_mul,mul_assoc,Weights.mean_scale]

omit [Fintype V] in
lemma signed_point (σ : Weights W) {j : ℝ} {r : W → ℝ} {y : V}
    (hj' : 0 ≤ j) (hj : j ≤ J y) (hg : 0 ≤ g y) (hx : ∀ i, X i y = j - 2*j*r i) :
    0 - g y * (J y * negative σ L y) - 2 * (g y*j*Ent.adjoint σ L r y) ≤
      g y * σ.mean fun i => L i y * X i y := by
  have hl : -raw σ L y ≤ negative σ L y := le_max_left _ _
  have hn : 0 ≤ negative σ L y := le_max_right _ _
  have he : (σ.mean fun i => L i y * X i y) =
      j * raw σ L y - 2*j*Ent.adjoint σ L r y := by
    unfold raw Ent.adjoint
    rw [← Weights.mean_scale,← Weights.mean_scale,← Weights.mean_sub]
    exact Ent.eq_mean _ fun i _ => by rw [hx]; ring
  rw [he]
  have hb := (mul_le_mul_of_nonneg_left hl hj').trans (mul_le_mul_of_nonneg_right hj hn)
  linarith only [mul_le_mul_of_nonneg_left hb hg]


end Pattern

end Subthree
