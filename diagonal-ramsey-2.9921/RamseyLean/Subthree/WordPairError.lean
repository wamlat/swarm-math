import Subthree.WordPairRefine

/-! Small mean-square changes in a prediction are negligible when weighted by counts of bounded second moment. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells Loeb
variable {S : Lists W L n} {G : ∀ i, L i → L i → Prop}
  {μ : ∀ i, Weights (W i)} [∀ i, DecidableEq (W i)]
  {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {a : ∀ i, I i → L i} {b : ∀ i, J i → L i}

omit [∀ i, DecidableEq (W i)] in
lemma pair_error (μ : ∀ i, Weights (W i))
    {f g : ∀ i, W i → I i → ℝ} {H : ∀ i, W i → W i → ℝ}
    (hs : Square (draws μ) (fun i w => matchesAt (f i) (g i) w.1 w.2))
    (he : Tendsto (fun i => (draws μ i).mean (fun w => H i w.1 w.2 ^ 2)) U (𝓝 0)) :
    Tendsto (fun i => onHits (μ i) (f i) (g i) (fun _ => H i)) U (𝓝 0) := by
  obtain ⟨M,hm⟩ := hs
  have hz := he.const_mul M
  rw [mul_zero] at hz
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hm,hz.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with i hi hj
  rw [Real.dist_eq,sub_zero,onHits_plain]
  apply (sq_lt_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]
  exact lt_of_le_of_lt ((Variation.cs _ _ _).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hi)
      (Weights.mean_nonneg _ fun _ => sq_nonneg _))) hj

end Subthree.Frob.Lists
