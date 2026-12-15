import Subthree.WitnessEnvelope

/-! Pointwise remainder bound on the graph for every sampled path, row and column. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


theorem clipped_bound (hi : d.Ready i) (hs : d.Narrow (R.pwr i)) (l : Bool)
    (v : Path R i) (u : R.Row i) (y : R.Col i) :
    |d.clipped i l v u y| ≤ d.tailBound i l v y := by
  unfold clipped
  by_cases h : 0 < (d.σ i).mass u ∧ d.Good i v u ∧ d.Safe i l v u y
  · rw [hit_one h,one_mul]
    obtain ⟨hu,hg,hv⟩ := h
    obtain ⟨ha,hb,hc⟩ := d.tailBound_parts i l v y
    obtain ⟨h₁,h₂,h₃⟩ := d.radius_bounds (R.pwr i)
    have hx (r : Round R i) : -1 ≤ d.increments i l v u y r ∧
        d.increments i l v u y r ≤ d.radius (R.pwr i) := by
      have hh := d.increment_cap hi hu hg hv r
      exact ⟨hh.1,hh.2.1.trans h₂⟩
    have ht : (univ : Finset (Round R i)).card = rounds (R.pwr i) :=
      card_univ.trans (Fintype.card_fin _)
    by_cases hy : d.GoodColumn i l v y
    · by_cases he : d.central i l y
      · have hh (r : Round R i) : |d.increments i l v u y r| ≤ d.radius (R.pwr i) :=
          (d.small_increment hi hu hg hv hy he r).trans_eq h₃
        exact (Expansion.central ht.le hs.1 hs.2 hh he (d.mass_range i u)).trans ha
      have hh (r : Round R i) : d.base i l y - d.radius (R.pwr i) ≤
          d.mass i u * d.increments i l v u y r :=
        (sub_le_sub le_rfl h₁).trans (d.coarse_lower hi hu hg hv hy r)
      exact (Expansion.outer ht hs.1 hs.2 hx he (d.mass_range i u) hh).trans (hb he)
    exact (Expansion.bad ht.le hs.1 hs.2 hx _ (d.mass_range i u)).trans (hc hy)
  rw [hit_zero h,zero_mul,abs_zero]
  exact (d.tailBound_mem i l v y).1


end DeletionWitness

end Subthree.Run
