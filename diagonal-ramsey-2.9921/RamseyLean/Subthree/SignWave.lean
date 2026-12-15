import Subthree.SignBits

/-! Bound the two factors separately. The complex product is used
only through its imaginary part, scaled to keep the column test in [0,2]. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b c : ℝ}
  {a v : I → ℝ} {m : ℕ}

def lengthSq (a : I → ℝ) := ∑ i, a i ^ 2

def tilt (a : I → ℝ) := joint (fun i => bias (a i))

def phase (v : I → ℝ) (z : I → Bool) := ∏ i, spin (v i) (z i)

def wave (v : I → ℝ) (z : I → Bool) := 1 + (phase v z).im / 2

omit [DecidableEq I] in
lemma length_nn (a : I → ℝ) : 0 ≤ lengthSq a := sum_nonneg (fun _ _ => sq_nonneg _)

omit [DecidableEq I] in
lemma tilt_nn (ha : ∀ i, |a i| ≤ 1) (z : I → Bool) : 0 ≤ tilt a z :=
  joint_nn (fun i => bias_nn (ha i)) z

lemma tilt_mean (a : I → ℝ) : (law fair I).mean (tilt a) = 1 := by
  rw [tilt,mean_joint]
  simp only [bias_mass,prod_const_one]

lemma tilt_square (a : I → ℝ) :
    (law fair I).mean (fun z => tilt a z ^ 2) ≤ exp (lengthSq a) := by
  have h (z : I → Bool) : tilt a z ^ 2 = joint (fun i u => bias (a i) u ^ 2) z := by
    simp only [tilt,joint,prod_pow]
  simp only [h]
  rw [mean_joint,lengthSq,Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => fair.mean_nonneg fun _ => sq_nonneg _) (fun _ _ => bias_square _)

omit [DecidableEq I] in
lemma phase_square (v : I → ℝ) (z : I → Bool) : ‖phase v z‖^2 ≤ exp (lengthSq v) := by
  rw [phase,norm_prod,← prod_pow,lengthSq,Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ _ => spin_square _ _)

omit [DecidableEq I] in
lemma wave_box (hv : lengthSq v ≤ 1) (z : I → Bool) : 0 ≤ wave v z ∧ wave v z ≤ 2 := by
  have hn : ‖phase v z‖ ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    exact (phase_square v z).trans ((Real.exp_le_exp.mpr hv).trans
      (by linarith only [Real.exp_one_lt_d9]))
  obtain ⟨hl,hr⟩ := abs_le.mp ((Complex.abs_im_le_norm _).trans hn)
  unfold wave
  constructor <;> linarith only [hl,hr]

end Subthree.Signs
