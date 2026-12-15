import Subthree.LikelihoodTaylorProduct

/-! Multiplication by the argument shifts the coefficient sequence. A local derivative identity therefore gives a recurrence. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}
variable {p' : ℕ} {a : ℝ}
open Ent.Normal (turn turn_meas turn_pair turn_square)
open scoped ENNReal
open Ent.Normal (slide stretch slide_meas stretch_meas rent gain surplus fee)
open Regular.Rescale (weight weight_pos)
open Ent (Cost)
variable {σ x : ℝ}
open scoped NNReal
variable {z : ℂ} {R : ℝ} {r₀ : ℝ≥0}
variable {F G : ℂ → ℂ} {a' b' : ℂ}

lemma taylor_shift (hf : AnalyticAt ℂ F 0) (n : ℕ) :
    taylor (fun z => z * F z) (n+1) = taylor F n := by
  change taylor (fun z => id z * F z) (n+1) = _
  rw [taylor_product (F := id) analyticAt_id hf,sum_eq_single_of_mem 1
    (mem_range.mpr (by omega))]
  · rw [taylor,iteratedDeriv_id]
    simp
  intro k _ hk
  rw [taylor,iteratedDeriv_id]
  simp [hk]

lemma taylor_add (hf : AnalyticAt ℂ F 0) (hg : AnalyticAt ℂ G 0) (n : ℕ) :
    taylor (fun z => F z + G z) n = taylor F n + taylor G n := by
  change taylor (F+G) n = _
  rw [taylor,iteratedDeriv_add hf.contDiffAt hg.contDiffAt,add_div,taylor,taylor]

lemma taylor_sum {G : A → ℂ → ℂ} (ha : ∀ i, AnalyticAt ℂ (G i) 0) (n : ℕ) :
    taylor (fun z => ∑ i, G i z) n = ∑ i, taylor (G i) n := by
  generalize (univ : Finset A) = D
  induction D using Finset.induction_on with
  | empty => simp [taylor]
  | @insert a D hm ih =>
    have ht : AnalyticAt ℂ (fun z => ∑ i ∈ D, G i z) 0 :=
      Finset.analyticAt_fun_sum _ (fun i _ => ha i)
    simp only [sum_insert hm,taylor_add (ha a) ht,ih]

end Chaos

end Subthree.Frob.Residual.Retain
