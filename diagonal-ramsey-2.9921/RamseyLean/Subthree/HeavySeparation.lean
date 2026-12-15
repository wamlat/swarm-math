import Subthree.HeavySparse

/-! The separated mass estimate of Section 43 and the unrestricted version for predicted entries. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}

def lightPairs (R : Lists W L n) (i : ℕ) := apart (R.μ i) (R.f i) (n i)

theorem separated_limit (R : Lists W L n) (hn : Tendsto n U atTop) (hd : 2 ≤ d) :
    Tendsto (R.heavyMass R.lightPairs d) U (𝓝 0) := by
  apply heavy_limit hn _ _ hd
  have hh (i : ℕ) : R.heavyMass R.lightPairs 2 i = 0 := by
    simp only [heavyMass,lightPairs,separated_empty,massOf,sum_empty]
  simp only [funext hh]
  exact tendsto_const_nhds

variable [∀ i, DecidableEq (W i)]

def Observation.forecasts (Z : Observation R) : Lists W L n where
  μ := R.μ
  f i := estimates (R.μ i) (Z.z i) (R.f i)
  k := R.k
  C := R.C
  valid := Z.accurate.mono fun _ hi => hi.fractional

theorem Observation.forecast_limit (Z : Observation R) (hn : Tendsto n U atTop)
    (hd : 2 ≤ d) :
    Tendsto (Z.forecasts.heavyMass (fun _ _ _ => True) d) U (𝓝 0) := by
  apply heavy_limit hn _ _ hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((Mixed.trace_rate R.k R.C Z.slow).zero.comp hn)
  · exact Eventually.of_forall fun _ => massOf_pos _ _ _
  filter_upwards [Z.accurate,Z.size_le,hn.eventually (cutoff_barrier R.C)]
    with i ha hb hc
  exact pair_trace ha hc hb

end Subthree.Frob.Lists
