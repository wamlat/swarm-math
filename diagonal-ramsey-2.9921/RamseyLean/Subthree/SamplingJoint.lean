import Subthree.WitnessProductLower

/-! The law for the two-stage sampling experiment. Independent slot choices are drawn after the long clique. -/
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

def joint (μ : Weights V) (η : Weights W) : Weights (V × W) where
  mass p := μ.mass p.1 * η.mass p.2
  nonneg p := mul_nonneg (μ.nonneg _) (η.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,η.total,mul_one,μ.total]

lemma joint_mean (μ : Weights V) (η : Weights W) (f : V × W → ℝ) :
    (joint μ η).mean f = μ.mean fun v => η.mean fun a => f (v,a) := by
  rw [Weights.mean,Fintype.sum_prod_type]
  simp only [joint,Weights.mean,mul_assoc,mul_sum]

lemma joint_swap (μ : Weights V) (η : Weights W) (f : V × W → ℝ) :
    (joint μ η).mean f = η.mean fun a => μ.mean fun v => f (v,a) :=
  (joint_mean μ η f).trans (μ.mean_comm η (fun v a => f (v,a)))

lemma joint_support {x : V × W} (h : 0 < (joint μ η).mass x) : 0 < μ.mass x.1 := by
  by_contra! hh
  have he := le_antisymm hh (μ.nonneg _)
  simp [joint,he] at h


end Sampling

end Subthree
