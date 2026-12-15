import Subthree.RetentionCombine

/-! Combine a first-order approximation with the higher-order matrix bounds before clipping. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}


variable {A : Type} {Q : R.RowMap i} {f g : R.Row i → R.Col i → ℝ}

lemma trial_decomposition (Q : R.RowMap i) (t : ℝ) (j : Bool)
    (f g : R.Row i → R.Col i → ℝ) :
    (projectedTrial Q t (fun v y => 1+t*g v y+f v y)).error j =
      t • (R.code j i g - Q * R.code j i (R.normalized j i)) + R.code j i f := by
  rw [trial_error_eq Q t (fun v y => 1+t*g v y)]
  have he : (fun v y => 1+t*g v y+f v y - (1+t*g v y)) = f := by funext v y; ring
  rw [he]
  unfold Trial.error projectedTrial code
  simp only [add_sub_cancel_left,encode_smul,smul_sub,Matrix.smul_mul]

lemma trial_cut (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hg : ‖R.code j i g - Q * R.code j i (R.normalized j i)‖^2 ≤ ε/16)
    (hf : Top (R.code j i f) ((R.pwr i:ℝ)^2) (ε/16)) :
    Top ((projectedTrial Q t (fun v y => 1+t*g v y+f v y)).error j) ((R.pwr i:ℝ)^2)
      (ε/4) := by
  intro I _ D hd hn
  rw [trial_decomposition]
  have hu := pow_le_one₀ ht.1 ht.2 (n := 2)
  have hp := (sq_nonneg _).trans hg
  have hh := mul_le_of_le_one_left hp hu
  exact Top.mono (δ := ε/4) (Top.add (Top.smul (Top.of_norm hg _) t) hf) le_rfl (by linarith only [hh]) D hd hn

theorem trial_sum_cut {s₀ : Finset A} {H : A → R.Row i → R.Col i → ℝ} {c e : A → ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hg : ‖R.code j i g - Q * R.code j i (R.normalized j i)‖^2 ≤ ε/16)
    (hh : ∀ d ∈ s₀, Top (R.code j i (H d)) ((R.pwr i:ℝ)^2) (e d))
    (hc : (∑ d ∈ s₀, (c d)^2) * ∑ d ∈ s₀, e d ≤ ε/16) :
    Top ((projectedTrial Q t
      (fun v y => 1+t*g v y+∑ d ∈ s₀, c d * H d v y)).error j) ((R.pwr i:ℝ)^2) (ε/4) :=
  trial_cut ht hg (Top.mono (combine_terms (f := H) hh c) le_rfl hc)

end Subthree.Run
