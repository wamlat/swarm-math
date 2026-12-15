import Subthree.SelectedRows

/-! An explicit logarithmic threshold. Above it the exceptional mass
is at most nδ/2. All constants are independent of the number of rows. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Weighted Finset

namespace Labels
variable {W I J : Type} [Fintype W] {μ : Weights W}
  {n k m : ℕ} {C D : ℝ} {f : W → I → ℝ} {h : W → J → ℝ}

def ell (δ : ℝ) := 1 - log δ
def offset (C D : ℝ) := 40/(leftRate C*rightRate D)
def timeScale (C D : ℝ) := (offset C D + 1)/rightRate D
def height (C D : ℝ) := 2*C*timeScale C D

lemma one_ell {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) : 1 ≤ ell δ :=
  by unfold ell; linarith only [Real.log_nonpos hd.le hu]

lemma rates (hc : 0 < C) (hd : 0 < D) :
    0 < leftRate C ∧ 0 < rightRate D ∧ 0 < offset C D ∧
    0 < timeScale C D ∧ 0 < height C D := by
  have ha := speed_pos hc
  have hb := speed_pos hd
  unfold height timeScale offset leftRate rightRate
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩

lemma threshold (hc : 0 < C) (hd : 0 < D) {δ : ℝ} (hp : 0 < δ) (hu : δ ≤ 1) :
    20*fee C D (timeScale C D * ell δ) ≤ δ/2 := by
  obtain ⟨ha,hb,hq,_⟩ := rates hc hd
  have he : exp (-(rightRate D * (timeScale C D * ell δ))) ≤ δ / offset C D := by
    have hl : -(rightRate D * (timeScale C D * ell δ)) ≤ log δ - offset C D := by
      unfold timeScale ell
      rw [← mul_assoc,mul_div_cancel₀ _ hb.ne']
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos hq.le (Real.log_nonpos hp.le hu)]
    apply (exp_le_exp.mpr hl).trans
    rw [Real.exp_sub,Real.exp_log hp]
    exact div_le_div_of_nonneg_left hp.le hq (by linarith only [add_one_le_exp (offset C D)])
  unfold fee
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (mul_pos ha hb).le)
    (by norm_num : (0:ℝ) ≤ 20)).trans
  unfold offset
  exact le_of_eq (by field_simp; ring)

def level (δ x : ℝ) := if δ ≤ x then x else 0

variable [Fintype I] [Fintype J]

def mass (M : I → J → ℝ) (δ : ℝ) (l : I) := ∑ q, level δ (M l q)

omit [Fintype I] in
lemma mass_eq (M : I → J → ℝ) (δ : ℝ) :
    mass M δ = rowSum M (fun l => high (M l) δ) := by
  funext l
  rw [rowSum,high,sum_filter]
  rfl

omit [Fintype I] in
lemma mass_nn (M : I → J → ℝ) {δ : ℝ} (hp : 0 < δ) (l : I) : 0 ≤ mass M δ l := by
  apply sum_nonneg
  intro q _
  unfold level
  split
  · exact hp.le.trans ‹_›
  exact le_rfl

def heavy (M : I → J → ℝ) (δ H : ℝ) := univ.filter fun l => H*ell δ < mass M δ l

variable [DecidableEq I] [DecidableEq J]

theorem Family.trimming (hf : Family μ f n k C) (hh : Family μ h n m D)
    {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (hs : shortCost n C D < n*δ) :
    let M := joint μ n f h
    ∑ l ∈ heavy M δ (height C D), mass M δ l ≤ n*δ/2 := by
  intro M
  have h₁ := (rates hf.constant hh.constant).2.2.2.1
  have h₂ := threshold hf.constant hh.constant hd hu
  unfold heavy height
  rw [mass_eq, mul_assoc (2*C)]
  apply (hf.exceptional hh hd (mul_pos h₁ (zero_lt_one.trans_le (one_ell hd hu))).le h₂ hs).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)


def jointCost (k : ℕ) (C D : ℝ) := k*height C D + 1

lemma Family.total_mass (hf : Family μ f n k C) (hh : Family μ h n m D)
    {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (hs : shortCost n C D < n*δ) :
    ∑ l, mass (joint μ n f h) δ l ≤ (n:ℝ)^2 * jointCost k C D * ell δ := by
  let M := joint μ n f h
  let H := height C D
  let S := heavy M δ H
  have hp : 0 < H := (rates hf.constant hh.constant).2.2.2.2
  have he := one_ell hd hu
  have he' := zero_lt_one.trans_le he
  have hlow (l : I) (hl : l ∈ univ \ S) : mass M δ l ≤ H * ell δ := by
    have hn := (mem_sdiff.mp hl).2
    exact not_lt.mp (fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hh' := (univ \ S).sum_le_card_nsmul (mass M δ) (H * ell δ) hlow
  rw [nsmul_eq_mul] at hh'
  have hsize : ((univ \ S).card:ℝ) ≤ k*(n:ℝ)^2 := by
    exact_mod_cast (card_le_univ _).trans hf.size
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hf.power
  have hn' : (n:ℝ)*δ/2 ≤ (n:ℝ)^2*ell δ := by
    apply le_trans _ (le_mul_of_one_le_right (sq_nonneg _) he)
    nlinarith only [hn,hu,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]
  rw [← sum_sdiff (f := mass M δ) (subset_univ S)]
  apply (add_le_add (hh'.trans (mul_le_mul_of_nonneg_right hsize (mul_pos hp he').le))
    ((hf.trimming hh hd hu hs).trans hn')).trans
  unfold jointCost H
  exact le_of_eq (by ring)

end Labels
end Subthree
