import Subthree.SamplingLinear

/-! The dependence of the replacement error on the two multiplier bounds is bilinear. -/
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

def Tests (η : Weights W) (ν : Weights Y) (L : W → Y → ℝ) (ρ : Weights V)
    (T : V → W → Y → ℝ) (D ε : ℝ) :=
  ∀ (f : W → ℝ) (g : Y → ℝ), (∀ i, |f i| ≤ 1) → (∀ y, |g y| ≤ 1) →
    Stable ρ D (fun x => value η ν (weight L f g) (T x)) ε

variable {L : W → Y → ℝ} {w : V → W → ℝ} {H : V → Y → ℝ}
  {f : W → ℝ} {g : Y → ℝ}

lemma Tests.rescale (ht : Tests η ν L ρ T D ε) (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ i, |f i| ≤ a) (hg : ∀ y, |g y| ≤ b) :
    Stable ρ D (fun x => value η ν (weight L f g) (T x)) (a*b*ε) := by
  have h := ht (fun i => f i/a) (fun y => g y/b)
    (fun i => by rw [abs_div,abs_of_pos ha,div_le_one ha]; exact hf i)
    (fun y => by rw [abs_div,abs_of_pos hb,div_le_one hb]; exact hg y)
  have e (x : V) : a*b*value η ν (weight L (fun i => f i/a) (fun y => g y/b)) (T x) =
      value η ν (weight L f g) (T x) := by
    unfold value
    simp_rw [← Weights.mean_scale]
    refine Ent.eq_mean _ fun i _ => Ent.eq_mean _ fun y _ => ?_
    unfold weight
    field_simp
  simpa only [e] using h.scale (mul_pos ha hb).le

lemma Tests.product (ht : Tests η ν L ρ (term w H) D ε) (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ x i, |w x i| ≤ a) (hh : ∀ x y, |H x y| ≤ b)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ y, |g y| ≤ 1) (x : V) :
    Stable ρ D (fun z =>
      value η ν (weight L f g) (fun i y => term w H x i y * term w H z i y))
      (a*b*ε+ε) := by
  simp_rw [value_product]
  apply Stable.sub _ (ht f g hf hg)
  apply ht.rescale ha hb
  · intro i
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf i)).trans (hw x i)
  intro y
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hg y)).trans (hh x y)


end Sampling

end Subthree
