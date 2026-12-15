import Subthree.SamplingBlockCompare

/-! Scaling and translation for the tested observation. Subtract the baseline before doing the first replacement. -/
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

lemma Stable.scale {f : V → ℝ} (hf : Stable ρ D f ε) (ha : 0 ≤ a) :
    Stable ρ D (fun v => a*f v) (a*ε) := by
  intro σ hσ
  rw [Weights.mean_scale,Weights.mean_scale,← mul_sub,abs_mul,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (hf σ hσ) ha

def weight (L : W → Y → ℝ) (f : W → ℝ) (g : Y → ℝ) (i : W) (y : Y) :=
  f i * g y * L i y

def term (w : V → W → ℝ) (H : V → Y → ℝ) (v : V) (i : W) (y : Y) :=
  w v i * H v y - 1

variable {L : W → Y → ℝ} {w : V → W → ℝ} {H : V → Y → ℝ}
  {f : W → ℝ} {g : Y → ℝ}

omit [Fintype V] in
lemma value_shift (η : Weights W) (ν : Weights Y) (L : W → Y → ℝ)
    (w : V → W → ℝ) (H : V → Y → ℝ) (f : W → ℝ) (g : Y → ℝ) (v : V) :
    value η ν (weight L f g) (term w H v) =
      (η.mean fun i => ν.mean fun y => f i*g y*L i y*(w v i*H v y)) -
      value η ν (weight L f g) (fun _ _ => 1) := by
  simp only [value,weight,term,mul_sub,mul_one,Weights.mean_sub]

omit [Fintype V] in
lemma value_product (η : Weights W) (ν : Weights Y) (L : W → Y → ℝ)
    (w : V → W → ℝ) (H : V → Y → ℝ) (f : W → ℝ) (g : Y → ℝ) (x z : V) :
    value η ν (weight L f g) (fun i y => term w H x i y * term w H z i y) =
      value η ν (weight L (fun i => f i * w x i) (fun y => g y * H x y)) (term w H z) -
      value η ν (weight L f g) (term w H z) := by
  rw [value,value,value,← Weights.mean_sub]
  refine Ent.eq_mean _ fun i _ => ?_
  rw [← Weights.mean_sub]
  exact Ent.eq_mean _ fun y _ => by unfold weight term; ring


end Sampling

end Subthree
