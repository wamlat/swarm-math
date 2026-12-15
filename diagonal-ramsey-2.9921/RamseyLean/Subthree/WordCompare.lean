import Subthree.WordNegligible

/-! For events known to the two observations the full forecast power replaces the admissible-word sum. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells
variable {V : ℕ → Type} [∀ i, Fintype (V i)] {S : Lists V L n}
  {G : ∀ i, L i → L i → Prop}

def restricted (R : Lists W L n) (S : Lists V L n) (G : ∀ i, L i → L i → Prop) (d i : ℕ) :=
  selectCount (R.f i) (S.f i) (allowed (G i) d)

structure Relation (R : Lists W L n) (S : Lists V L n) (G : ∀ i, L i → L i → Prop) : Prop where
  size : cubic n G
  left : ∀ᶠ i in U, permits (R.μ i) (R.f i) (n i) (G i)
  right : ∀ᶠ i in U, permits (S.μ i) (S.f i) (n i) (G i)

lemma sqrt_scale {f : ℕ → ℝ} (hf : Tendsto f U (𝓝 0)) (B : ℝ) :
    Tendsto (fun i => √(f i * B)) U (𝓝 0) := by
  simpa only [zero_mul,Real.sqrt_zero] using (hf.mul_const B).sqrt

variable [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (V i)]

theorem Relation.compare (hg : Relation R S G) (hn : Tendsto n U atTop)
    (Z : Observation R) (Y : Observation S) (d : ℕ)
    {f : ∀ i, W i → ℝ} {g : ∀ i, V i → ℝ} (hf : ∀ i x, |f i x| ≤ 1)
    (hg' : ∀ i y, |g i y| ≤ 1) (hz : ∀ᶠ i in U, Known (Z.z i) (f i))
    (hy : ∀ᶠ i in U, Known (Y.z i) (g i)) :
    Tendsto (fun i => Samples.corr (R.μ i) (S.μ i) (R.restricted S G d i) (f i) (g i) -
      Samples.corr (R.μ i) (S.μ i) (fun x y =>
        matchesAt (Z.forecasts.f i) (Y.forecasts.f i) x y ^ d) (f i) (g i)) U (𝓝 0) := by
  have hu := ((sqrt_scale (Z.error_zero hn d) (momentCap S.k d S.C)).add
    (sqrt_scale (Y.error_zero hn d) (momentCap R.k d R.C))).add
    (sqrt_scale (Z.omitted_zero hn hg.size d) (momentCap S.k d S.C))
  rw [add_zero,add_zero] at hu
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards [R.valid,S.valid,hg.left,hg.right,hz,hy] with i ha hb hp hq ht hu
  exact rectangle_cost ha hb hp hq (hf i) (hg' i) ht hu d

end Subthree.Frob.Lists
