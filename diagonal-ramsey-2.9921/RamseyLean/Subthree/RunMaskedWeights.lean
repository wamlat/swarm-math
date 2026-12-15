import Subthree.MaskedWeightedSign

/-! A single error term bounds every selected part of the masked score average. -/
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


theorem maskedX_weight (R : Run P) (j : Bool) (f g : ℕ → ℝ) :
    ∀ᶠ i in U, ∀ σ ρ, R.RestrictedPair f g i σ ρ → ∀ (T : R.Keeps i)
      (w : R.Row i → ℝ), (∀ u, w u ∈ Set.Icc (0:ℝ) 1) →
      -R.meanError j f g (R.pwr i) ≤ σ.mean (fun u => ρ.mean (R.maskedX i T j u) * w u) := by
  filter_upwards [R.matrix_input j] with i hi σ ρ h T w hw
  exact hi.weighted_sign h.1 h.2 (R.logEnvelope_nn _) (fun u y =>
    (hi.size u y).trans (R.logEnvelope_bound i)) (T j) hw

theorem score_weight (R : Run P) (j : Bool) (ht : 0 ≤ t) (f g : ℕ → ℝ) :
    ∀ᶠ i in U, ∀ σ ρ, R.RestrictedPair f g i σ ρ → ∀ (T : R.Keeps i)
      (w : R.Row i → ℝ), (∀ u, w u ∈ Set.Icc (0:ℝ) 1) →
      -R.scoreError j t f g (R.pwr i) ≤
        σ.mean (fun u => ρ.mean (R.maskedScore j t i T u) * w u) := by
  filter_upwards [R.maskedX_weight j f g,R.maskedX_weight (!j) f g] with i hi hi' σ ρ h T w hw
  have hx (u : R.Row i) : ρ.mean (R.maskedScore j t i T u) * w u =
      ρ.mean (R.maskedX i T j u) * w u + t * (ρ.mean (R.maskedX i T (!j) u) * w u) := by
    unfold maskedScore
    rw [Weights.mean_add,Weights.mean_scale,add_mul,mul_assoc]
  simp_rw [hx]
  rw [Weights.mean_add,Weights.mean_scale,scoreError,neg_add,← mul_neg]
  exact add_le_add (hi σ ρ h T w hw) (mul_le_mul_of_nonneg_left (hi' σ ρ h T w hw) ht)

end Subthree.Run
