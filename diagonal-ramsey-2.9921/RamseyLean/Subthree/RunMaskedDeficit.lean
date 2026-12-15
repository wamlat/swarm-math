import Subthree.RunMaskedWeights

/-! A bound on the total negative part of the inner mean, uniformly for every kept set, suffices even on very small events. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}
variable {T : R.Scores} {b c d M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {K : R.Scores}
  {σ : ∀ i, Weights (R.Tuple k i)} {D t : ℝ}
open Averaging
variable {H : ∀ k i, R.Tuple k i → Prop}

variable {q : Option Bool} {m : Ramsey.Mode} {G : Bool → R.Scores}

open Approximation
variable {L : Filter ℕ}

variable {i : ℕ} {F ε a : ℝ}

open Rates
variable {f g : ℕ → ℝ}


theorem score_deficit (R : Run P) (j : Bool) (ht : 0 ≤ t) (f g : ℕ → ℝ) :
    ∀ᶠ i in U, ∀ σ ρ, R.RestrictedPair f g i σ ρ → ∀ T : R.Keeps i,
      σ.mean (fun u => max (-(ρ.mean (R.maskedScore j t i T u))) 0) ≤
        R.scoreError j t f g (R.pwr i) := by
  filter_upwards [R.score_weight j ht f g] with i hi σ ρ h T
  let D := fun u => ρ.mean (R.maskedScore j t i T u)
  let w := fun u => if D u ≤ 0 then (1:ℝ) else 0
  have hw (u) : w u ∈ Set.Icc (0:ℝ) 1 := by unfold w; split <;> simp
  have hh (u) : D u * w u = -(max (-D u) 0) := by
    unfold w
    split
    · next he => rw [max_eq_left (neg_nonneg.mpr he),mul_one,neg_neg]
    next he => rw [max_eq_right (neg_nonpos.mpr (le_of_not_ge he)),mul_zero,neg_zero]
  have hv : -R.scoreError j t f g (R.pwr i) ≤ σ.mean (fun u => D u * w u) :=
    hi σ ρ h T w hw
  simp only [hh,Weights.mean,mul_neg,sum_neg_distrib,neg_le_neg_iff] at hv
  exact hv

theorem masked_deficit (R : Run P) (j : Bool) (ht : 0 ≤ t) (hf : Slow f)
    (hg : Degree g (1/2)) (he : 0 < ε) :
    ∀ᶠ i in U, ∀ σ ρ, R.RestrictedPair f g i σ ρ → ∀ T : R.Keeps i,
      σ.mean (fun u => max (-(ρ.mean (R.maskedScore j t i T u))) 0) ≤ ε := by
  have hx := (R.scoreError_rapid j t hf hg).zero.comp R.pwr_limit
  filter_upwards [R.score_deficit j ht f g,hx.eventually (ge_mem_nhds he)] with i hi he' σ ρ h T
  exact (hi σ ρ h T).trans he'

end Subthree.Run
