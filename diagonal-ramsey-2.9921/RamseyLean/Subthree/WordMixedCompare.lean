import Subthree.WordMixedCost

/-! Comparison with the unrestricted sum on predicted lists for any prescribed classes. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells
variable {V : ℕ → Type} [∀ i, Fintype (V i)] {S : Lists V L n}
  {G : ∀ i, L i → L i → Prop}

def onlyClass (R : Lists W L n) (B : ∀ i, Set (L i)) : Lists W L n where
  μ := R.μ
  f i := inClass (R.f i) (B i)
  k := R.k
  C := R.C
  valid := R.valid.mono fun _ hi => hi.in_class _

def classWords (R : Lists W L n) (S : Lists V L n) (G : ∀ i, L i → L i → Prop)
    (A : Fin d → ∀ i, Set (L i)) (i : ℕ) :=
  selectCount (R.f i) (S.f i) (choices (G i) (fun j => A j i))

def fullWords (R : Lists W L n) (S : Lists V L n) (A : Fin d → ∀ i, Set (L i)) (i : ℕ) :=
  selectCount (R.f i) (S.f i) (selected (fun j => A j i))

variable [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (V i)]

theorem Relation.mixed (hg : Relation R S G) (hn : Tendsto n U atTop)
    (Z : Observation R) (Y : Observation S) (A : Fin d → ∀ i, Set (L i))
    {f : ∀ i, W i → ℝ} {g : ∀ i, V i → ℝ} (hf : ∀ i x, |f i x| ≤ 1)
    (hg' : ∀ i y, |g i y| ≤ 1) (hz : ∀ᶠ i in U, Known (Z.z i) (f i))
    (hy : ∀ᶠ i in U, Known (Y.z i) (g i)) :
    Tendsto (fun i => Samples.corr (R.μ i) (S.μ i) (R.classWords S G A i) (f i) (g i) -
      Samples.corr (R.μ i) (S.μ i) (Z.forecasts.fullWords Y.forecasts A i) (f i) (g i)) U (𝓝 0) := by
  have hu := ((sqrt_scale (Z.error_zero hn d) (momentCap S.k d S.C)).add
    (sqrt_scale (Y.error_zero hn d) (momentCap R.k d R.C))).add
    (sqrt_scale (Z.omitted_zero hn hg.size d) (momentCap S.k d S.C))
  rw [add_zero,add_zero] at hu
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards [R.valid,S.valid,hg.left,hg.right,hz,hy] with i ha hb hp hq ht hu
  exact mixed_cost ha hb hp hq (hf i) (hg' i) ht hu (fun j => A j i)

end Subthree.Frob.Lists
