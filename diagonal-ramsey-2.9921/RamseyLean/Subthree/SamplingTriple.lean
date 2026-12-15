import Subthree.WitnessMeanSquare

/-! Cauchy–Schwarz over path, row and column, allowing the test to depend on all three. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

variable {W Y : Type} [Fintype W] [Fintype Y]
  {η : Weights W} {ν : Weights Y} {A : W → Y → ℝ} {T : V → W → Y → ℝ}
  {law : Weights (Fin (k*m) → V)} {r s : Fin k}

variable {L X : W → Y → ℝ} {p f : W → ℝ} {g : Y → ℝ}
  {γ : Weights Y} {w : V → W → ℝ} {H : V → Y → ℝ} {B C : ℝ}

def integral (μ : Weights V) (η : Weights W) (ν : Weights Y) (x : V → W → Y → ℝ) :=
  μ.mean fun v => η.mean fun i => ν.mean fun y => x v i y

lemma cs_three (μ : Weights V) (η : Weights W) (ν : Weights Y)
    (x y : V → W → Y → ℝ) :
    (integral μ η ν (fun v i z => x v i z * y v i z))^2 ≤
      integral μ η ν (fun v i z => (x v i z)^2) * integral μ η ν (fun v i z => (y v i z)^2) := by
  have h := Variation.cs (joint μ (joint η ν))
    (fun t => x t.1 t.2.1 t.2.2) (fun t => y t.1 t.2.1 t.2.2)
  simp only [joint_mean] at h
  exact h

lemma compare_three (μ : Weights V) (η : Weights W) (ν : Weights Y)
    {x y : V → W → Y → ℝ} (hb : 0 ≤ b)
    (hx : integral μ η ν (fun v i z => (x v i z-1)^2) ≤ a)
    (hy : integral μ η ν (fun v i z => (y v i z)^2) ≤ b^2) :
    |integral μ η ν (fun v i z => x v i z * y v i z) - integral μ η ν y| ≤ √a*b := by
  have hn : 0 ≤ a := le_trans (μ.mean_nonneg fun _ =>
    η.mean_nonneg fun _ => ν.mean_nonneg fun _ => sq_nonneg _) hx
  have he := cs_three μ η ν (fun v i z => x v i z - 1) y
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hn]
  apply le_trans _ (mul_le_mul hx hy (μ.mean_nonneg fun _ =>
    η.mean_nonneg fun _ => ν.mean_nonneg fun _ => sq_nonneg _) hn)
  simpa only [integral,sub_one_mul,Weights.mean_sub] using he


end Sampling

end Subthree
