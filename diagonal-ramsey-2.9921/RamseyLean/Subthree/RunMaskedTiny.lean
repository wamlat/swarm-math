import Subthree.RunMaskedThreshold

/-! The combined diagonal and small rectangle errors still vanish after any prescribed polynomial number of tests. -/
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


def tiny (R : Run P) (F : ℝ) (k i : ℕ) :=
  F * ((1 + R.maskBound i)*R.threshold k i + R.threshold k i)

lemma tiny_nn (R : Run P) (hF : 0 ≤ F) (k i : ℕ) : 0 ≤ R.tiny F k i := by
  have ht := R.threshold_pos k i
  have hb := R.maskBound_nn i
  unfold tiny
  positivity

lemma tiny_rate (R : Run P) (F : ℝ) (k i : ℕ) :
    (R.pwr i:ℝ)^k * R.tiny F k i =
      F * (2*((R.pwr i:ℝ)⁻¹)^2 + 2*(2/R.c)^2*(R.pwr i:ℝ)⁻¹) := by
  unfold tiny threshold maskBound
  rw [pow_add]
  have hn := R.pwr_pos i
  field_simp
  ring

lemma tiny_limit (R : Run P) (F : ℝ) (k : ℕ) :
    Tendsto (fun i => (R.pwr i:ℝ)^k * R.tiny F k i) U (𝓝 0) := by
  have hn : Tendsto (fun i => (R.pwr i:ℝ)⁻¹) U (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp R.pwr_limit)
  have h := (((hn.pow 2).const_mul 2).add (hn.const_mul (2*(2/R.c)^2))).const_mul F
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at h
  simp_rw [R.tiny_rate F k]
  exact h

lemma log_threshold (R : Run P) (k i : ℕ) :
    log (R.threshold k i)⁻¹ = (k+2:ℕ) * log (R.pwr i) := by
  rw [threshold,inv_inv,log_pow]

end Subthree.Run
