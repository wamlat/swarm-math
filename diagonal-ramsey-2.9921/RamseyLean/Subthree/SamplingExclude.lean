import Subthree.SamplingCutBlock

/-! Average the cost of restoring deleted rows under an arbitrary sampling law. -/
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

variable {P : V → W → Prop}

lemma mean_sqrt_le (μ : Weights V) {u : V → ℝ} (hu : ∀ i, 0 ≤ u i) :
    μ.mean (fun i => √(u i)) ≤ √(μ.mean u) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (μ.mean_nonneg hu)]
  apply (Mixed.sq_mean μ _).trans
  exact μ.mean_mono fun i => (Real.sq_sqrt (hu i)).le

lemma Cut.exclude (hh : ∀ v, Cut η ν L (T v) b) (hb : 0 ≤ b)
    (hf : Pattern.UnitTest f) (hg : Pattern.UnitTest g)
    (he : risk μ η (fun v i => ¬P v i) ≤ ε) :
    μ.mean (fun v => value η ν (weight L f g) (T v)) -
    μ.mean (fun v => value η ν (weight L (fun i => hit (P v i)*f i) g) (T v)) ≤ b*√ε := by
  let q := fun v i => hit (¬ P v i)
  have hi (v : V) : value η ν (weight L f g) (T v) -
      value η ν (weight L (fun i => hit (P v i)*f i) g) (T v) =
      value η ν (weight L (fun i => q v i*f i) g) (T v) := by
    rw [value,value,value,← Weights.mean_sub]
    refine Ent.eq_mean _ fun i _ => ?_
    rw [← Weights.mean_sub]
    refine Ent.eq_mean _ fun y _ => ?_
    dsimp only [weight,q]
    by_cases h : P v i
    · rw [hit_one h,hit_zero (not_not.mpr h)]
      ring
    rw [hit_zero h,hit_one h]
    ring
  have hq (v i) : |q v i*f i| ≤ 1 * q v i := by
    have hn : 0 ≤ q v i := (hit_mem _).1
    rw [one_mul,abs_mul,abs_of_nonneg hn,abs_of_nonneg (hf i).1]
    exact mul_le_of_le_one_right hn (hf i).2
  rw [← Weights.mean_sub]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((mean_sqrt_le μ (u := fun v => η.mean (q v)) (fun _ =>
      η.mean_nonneg fun _ => (hit_mem _).1)).trans (Real.sqrt_le_sqrt he)) hb)
  rw [← Weights.mean_scale]
  apply μ.mean_mono
  intro v
  rw [hi]
  have h := hh v (p := q v) (g := g) (fun _ => hit_mem _) zero_le_one zero_le_one
    (hq v) (fun y => (abs_of_nonneg (hg y).1).trans_le (hg y).2)
  rw [one_mul,one_mul] at h
  exact le_of_abs_le h


end Sampling

end Subthree
