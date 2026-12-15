import Subthree.ClusterFailure

/-! For a fixed stage the path term vanishes in the graph limit. The two other errors then tend to zero with the stage. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n}

def found (R S : Lists W L n) (i : ℕ) (w : Loeb.Pair W i) :=
  matchSet (R.f i) (S.f i) w

def failure (R S : Lists W L n) (r : ℕ) : Event (Loeb.Pair W) :=
  fun i => {w | ¬Clustered (R.larger S i) (n i) r (R.found S i w)}

lemma failure_prob [∀ i, DecidableEq (L i)] (R S : Lists W L n) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) (r : ℕ) :
    prob (Loeb.draws R.μ) (R.failure S r) ≤ stageError R.k S.k R.C S.C r := by
  have hg := S.valid
  rw [h] at hg
  have ht := (((pairLevel_zero.comp hn).pow 2).const_mul
    ((R.k:ℝ)*(zoneSize r:ℝ)^2)).const_add (stageError R.k S.k R.C S.C r)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at ht
  apply le_of_tendsto_of_tendsto (prob_lim _ _) ht
  filter_upwards [R.valid,hg,hn.eventually (cutoff_barrier R.C),
    hn.eventually (cutoff_barrier S.C),(pairLevel_zero.comp hn).eventually
      (ge_mem_nhds (radius_pos r))] with i hi hj hc hd hr
  apply le_trans _ (failure_mean hi hj hc hd hr)
  apply Weights.mean_mono
  intro w
  by_cases hh : Clustered (R.larger S i) (n i) r (R.found S i w) <;>
    simp only [larger,found] at hh <;> simp [mark,failure,larger,found,hh]

theorem failure_zero [∀ i, DecidableEq (L i)] (R S : Lists W L n) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) :
    Tendsto (fun r => prob (Loeb.draws R.μ) (R.failure S r)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (stageError_zero R.k S.k R.C S.C) (fun _ => prob_nn _ _) (failure_prob R S h hn)

end Subthree.Frob.Lists
