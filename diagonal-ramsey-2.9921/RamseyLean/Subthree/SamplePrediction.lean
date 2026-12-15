import Subthree.SampleCounts

/-! Predictions on any small row partitions are visible from countably many row levels, even after further refinements. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}

variable [∀ i, Nonempty (W i)] [∀ i, DecidableEq (W i)]

def forecastKernel (R S : Lists W L n) (P Q : Partition W n) :=
  (R.conditioned P).matchKernel (S.conditioned Q)

theorem forecast_visible (R S : Lists W L n) (P Q : Partition W n)
    (hn : Tendsto n U atTop) (h : S.μ = R.μ) :
    Loeb.visible R.μ (R.forecastKernel S P Q) := by
  have ht := compact_counts (S := S.conditioned Q) (R.conditioned P) hn (conditional_length S Q)
  change Tables.compact R.μ S.μ (R.forecastKernel S P Q) at ht
  rw [h] at ht
  exact Loeb.compact_visible (count_square (R.conditioned P) (S.conditioned Q) h) ht

omit [∀ i, Nonempty (W i)] in
lemma forecast_eq (R S : Lists W L n) (P Q : Partition W n)
    (i : ℕ) (x y : W i) : R.forecastKernel S P Q i x y =
      (law (R.μ i) (P.part i) x).mean fun a =>
        (law (S.μ i) (Q.part i) y).mean (R.matchKernel S i a) :=
  Mixed.prediction (R.μ i) (S.μ i) _ _ _ _ x y

end Subthree.Frob.Lists
