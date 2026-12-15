import Subthree.MaskedErrorRate

/-! Both graph matrices use a common logarithmic envelope. The masked lower bound is uniform in the kept sets. -/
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


def logEnvelope (R : Run P) (n : ℕ) := |log (2/R.c)| + log n

lemma logEnvelope_nn (R : Run P) (n : ℕ) : 0 ≤ R.logEnvelope n :=
  add_nonneg (abs_nonneg _) (Rates.log_nn n)

lemma logEnvelope_slow (R : Run P) : Slow R.logEnvelope :=
  (Slow.constant _).add slow_log

lemma logEnvelope_bound (R : Run P) (i : ℕ) :
    2/R.c * R.pwr i ≤ exp (R.logEnvelope (R.pwr i)) := by
  have h := R.hc
  rw [logEnvelope,exp_add,exp_log (R.pwr_pos i)]
  exact mul_le_mul_of_nonneg_right ((log_le_iff_le_exp (by positivity : 0 < 2/R.c)).mp
    (le_abs_self _)) (R.pwr_pos i).le

def meanError (R : Run P) (j : Bool) (f g : ℕ → ℝ) (n : ℕ) :=
  Ent.err (s.price j) R.δ R.c (f n) (g n) (R.logEnvelope n) / n

lemma meanError_rapid (R : Run P) (j : Bool) (hf : Slow f) (hg : Degree g (1/2)) :
    Rapid (R.meanError j f g) :=
  masked_rapid hf hg R.logEnvelope_slow _ _ _

theorem maskedX_lower (R : Run P) (j : Bool) (f g : ℕ → ℝ) :
    ∀ᶠ i in U, ∀ (σ ρ : Weights (R.Row i)),
      Ent.Density σ (R.rowWeights i) (f (R.pwr i)) →
      Ent.Density ρ (R.rowWeights i) (g (R.pwr i)) →
      ∀ T : R.Keeps i, -R.meanError j f g (R.pwr i) ≤
        σ.mean (fun u => ρ.mean (R.maskedX i T j u)) := by
  filter_upwards [R.matrix_input j] with i hi σ ρ hs hr T
  exact hi.masked_sign hs hr (R.logEnvelope_nn _) (fun u y =>
    (hi.size u y).trans (R.logEnvelope_bound i)) (T j)

end Subthree.Run
