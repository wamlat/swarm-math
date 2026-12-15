import Subthree.WordTransfer

/-! Counts, their powers and all restricted ordered selections have bounded second moments on the paired row space. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n} {G : ∀ i, L i → L i → Prop}
  {μ : ∀ i, Weights (W i)} {F : Loeb.Point (Loeb.Pair W) → ℝ}

def paired (K : ∀ i, W i → W i → ℝ) (i : ℕ) (w : Loeb.Pair W i) := K i w.1 w.2

lemma count_powers (R S : Lists W L n) (h : S.μ = R.μ) (d : ℕ) :
    Loeb.Square (Loeb.draws R.μ) (fun i w => paired (R.matchKernel S) i w ^ d) := by
  refine ⟨momentCap R.k (d*2) S.C,?_⟩
  filter_upwards [count_moments R S h (d*2)] with i hi
  rw [abs_of_nonneg (Weights.mean_nonneg _ fun _ => sq_nonneg _)]
  simpa only [paired,pow_mul] using hi

lemma restricted_powers (R S : Lists W L n) (h : S.μ = R.μ)
    (G : ∀ i, L i → L i → Prop) (d e : ℕ) :
    Loeb.Square (Loeb.draws R.μ) (fun i w => paired (R.restricted S G d) i w ^ e) := by
  apply Bounded.mono (count_powers R S h (d*e))
  filter_upwards [R.valid,S.valid] with i hf hg
  rw [abs_of_nonneg (Weights.mean_nonneg _ fun _ => sq_nonneg _)]
  apply Weights.mean_mono
  intro w
  have hu := hf.select_range hg (allowed (G i) d) w.1 w.2
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hu.1 e) (pow_le_pow_left₀ hu.1 hu.2 e) 2

lemma restricted_square (R S : Lists W L n) (h : S.μ = R.μ)
    (G : ∀ i, L i → L i → Prop) (d : ℕ) :
    Loeb.Square (Loeb.draws R.μ) (paired (R.restricted S G d)) := by
  simpa only [pow_one] using restricted_powers R S h G d 1

end Subthree.Frob.Lists
