import Subthree.WordMixedCompare

/-! All fixed powers of sums over arbitrary sets of words have bounded second moments. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n} {G : ∀ i, L i → L i → Prop}
  {μ : ∀ i, Weights (W i)} {F : Loeb.Point (Loeb.Pair W) → ℝ}

lemma selection_powers (R S : Lists W L n) (h : S.μ = R.μ)
    (T : ∀ i, Finset (Fin d → L i)) (e : ℕ) :
    Loeb.Square (Loeb.draws R.μ)
      (fun i w => selectCount (R.f i) (S.f i) (T i) w.1 w.2 ^ e) := by
  apply Bounded.mono (count_powers R S h (d*e))
  filter_upwards [R.valid,S.valid] with i hf hg
  rw [abs_of_nonneg (Weights.mean_nonneg _ fun _ => sq_nonneg _)]
  apply Weights.mean_mono
  intro w
  have hu := hf.select_range hg (T i) w.1 w.2
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hu.1 e) (pow_le_pow_left₀ hu.1 hu.2 e) 2

lemma class_square (R S : Lists W L n) (h : S.μ = R.μ)
    (G : ∀ i, L i → L i → Prop) (A : Fin d → ∀ i, Set (L i)) :
    Loeb.Square (Loeb.draws R.μ) (paired (R.classWords S G A)) := by
  simpa only [pow_one] using!
    selection_powers R S h (fun i => choices (G i) (fun j => A j i)) 1

lemma full_square (R S : Lists W L n) (h : S.μ = R.μ)
    (A : Fin d → ∀ i, Set (L i)) :
    Loeb.Square (Loeb.draws R.μ) (paired (R.fullWords S A)) := by
  simpa only [pow_one] using! selection_powers R S h (fun i => selected (fun j => A j i)) 1

end Subthree.Frob.Lists
