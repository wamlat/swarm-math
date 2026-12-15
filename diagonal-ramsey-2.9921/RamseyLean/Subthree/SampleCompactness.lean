import Subthree.SampleUnclip

/-! Finite table approximation of conditional match predictions in Section 45, allowing different row laws and observations. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Samples
variable {V : ℕ → Type} [∀ i, Fintype (V i)] {S : Lists V L n}
  {T : ∀ i, W i → V i → ℝ} {B : ℝ}

theorem compact_counts (R : Lists W L n) (hn : Tendsto n U atTop) (hs : shortLength S) :
    Tables.compact R.μ S.μ (fun i => matchesAt (R.f i) (S.f i)) := by
  have hd : Tables.detects R.μ S.μ (fun i => matchesAt (R.f i) (S.f i)) :=
    fun T _ hB hb ht => vanishing_pair (R := R) (T := T) hn hs hB hb ht
  apply hd.compact (b := momentBound (speed (R.k*S.C)) (1+4*(R.k:ℝ)) 3)
  · filter_upwards [R.valid,S.valid] with i hf hg using hf.matches_nn hg
  filter_upwards [R.valid,S.valid] with i hf hg
  exact Weights.mean_le _ fun x => hf.match_moment hg x 3

variable [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (W i)]

lemma Observation.short (Y : Observation S) : Y.forecasts.shortLength := by
  refine ⟨_,Rates.length_limit S.k S.C Y.slow,?_⟩
  filter_upwards [S.valid,Y.accurate,Y.size_le] with i hf ha hb
  exact ha.length.trans (length_increase hf hb _)

theorem Observation.compact (Z : Observation R) (Y : Observation S) (hn : Tendsto n U atTop) :
    Tables.compact R.μ S.μ
      (fun i => matchesAt (Z.forecasts.f i) (Y.forecasts.f i)) :=
  compact_counts (S := Y.forecasts) Z.forecasts hn (Observation.short Y)

end Subthree.Frob.Lists
