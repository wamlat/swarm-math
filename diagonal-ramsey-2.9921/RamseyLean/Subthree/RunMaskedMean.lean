import Subthree.RunMaskedError

/-! Restricted mean scores are asymptotically nonnegative for both color choices, even after arbitrary fixed deletions. -/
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


def RestrictedPair (R : Run P) (f g : ℕ → ℝ) (i : ℕ) (σ ρ : Weights (R.Row i)) :=
  Ent.Density σ (R.rowWeights i) (f (R.pwr i)) ∧ Ent.Density ρ (R.rowWeights i) (g (R.pwr i))

def scoreError (R : Run P) (j : Bool) (t : ℝ) (f g : ℕ → ℝ) (n : ℕ) :=
  R.meanError j f g n + t * R.meanError (!j) f g n

lemma scoreError_rapid (R : Run P) (j : Bool) (t : ℝ) (hf : Slow f) (hg : Degree g (1/2)) :
    Rapid (R.scoreError j t f g) :=
  (R.meanError_rapid j hf hg).add ((R.meanError_rapid (!j) hf hg).const t)

theorem score_lower (R : Run P) (j : Bool) (ht : 0 ≤ t) (f g : ℕ → ℝ) :
    ∀ᶠ i in U, ∀ σ ρ, R.RestrictedPair f g i σ ρ → ∀ T : R.Keeps i,
      -R.scoreError j t f g (R.pwr i) ≤ σ.mean (fun u => ρ.mean (R.maskedScore j t i T u)) := by
  filter_upwards [R.maskedX_lower j f g,R.maskedX_lower (!j) f g] with i hi hi' σ ρ h T
  have hx (u : R.Row i) : ρ.mean (R.maskedScore j t i T u) =
      ρ.mean (R.maskedX i T j u) + t * ρ.mean (R.maskedX i T (!j) u) := by
    unfold maskedScore
    rw [Weights.mean_add,Weights.mean_scale]
  simp_rw [hx]
  rw [Weights.mean_add,Weights.mean_scale,scoreError,neg_add,← mul_neg]
  exact add_le_add (hi σ ρ h.1 h.2 T) (mul_le_mul_of_nonneg_left (hi' σ ρ h.1 h.2 T) ht)

theorem masked_mean (R : Run P) (j : Bool) (ht : 0 ≤ t) (hf : Slow f)
    (hg : Degree g (1/2)) (he : 0 < ε) :
    ∀ᶠ i in U, ∀ σ ρ, R.RestrictedPair f g i σ ρ → ∀ T : R.Keeps i,
      -ε ≤ σ.mean (fun u => ρ.mean (R.maskedScore j t i T u)) := by
  have hx := (R.scoreError_rapid j t hf hg).zero.comp R.pwr_limit
  filter_upwards [R.score_lower j ht f g,hx.eventually (ge_mem_nhds he)] with i hi he' σ ρ h T
  exact (neg_le_neg he').trans (hi σ ρ h T)

end Subthree.Run
