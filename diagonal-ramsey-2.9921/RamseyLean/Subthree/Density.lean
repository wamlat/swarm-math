import Subthree.Estimates

/-! Section 34. Density restrictions on the retained rows and arbitrary
row multipliers in [0,1]. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset
variable {V W : Type} [Fintype V] [Fintype W] {μ σ : Weights W} {ν : Weights V}
  {L : W → V → ℝ} {u δ c h : ℝ}

structure Density (σ μ : Weights W) (h : ℝ) : Prop where
  nn : 0 ≤ h
  bound : ∀ i, σ.mass i ≤ exp h * μ.mass i

lemma Density.change (d : Density σ μ h) (f : W → ℝ) :
    σ.mean (fun i => exp (f i-h)) ≤ μ.mean (fun i => exp (f i)) := by
  apply sum_le_sum
  intro i _
  have ht := mul_le_mul_of_nonneg_right (d.bound i) (exp_pos (f i-h)).le
  rwa [mul_comm (exp h),mul_assoc,← exp_add,add_sub_cancel] at ht

lemma square {x t : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    (t*x)^2 ≤ 2*h^2 + 2*exp (2*t*|x|-h) := by
  have ha : 0 ≤ t*|x| := mul_nonneg ht (abs_nonneg _)
  rw [← sq_abs (t*x),abs_mul,abs_of_nonneg ht]
  rcases le_total (t*|x|) h with he|he
  · linarith only [pow_le_pow_left₀ ha he 2,sq_nonneg h,(exp_pos (2*t*|x|-h)).le]
  have hu : t*|x| - h ≤ exp (t*|x|-h/2) := by
    linarith only [Real.add_one_le_exp (t*|x|-h/2),hh]
  have hv := pow_le_pow_left₀ (sub_nonneg.mpr he) hu 2
  rw [← exp_nat_mul] at hv
  push_cast at hv
  rw [show 2*(t*|x|-h/2)=2*t*|x|-h by ring] at hv
  linarith only [hv,sq_nonneg (t*|x|-2*h)]

def scale (u δ c : ℝ) := C u δ/(c/2)
def logBound (u δ h : ℝ) := 1+(h+3)/C u δ

namespace Restricted
variable (H : Restricted μ ν L u δ c) (d : Density σ μ h)
include H d

theorem second {g : V → ℝ} (hg : ∀ i, |g i| ≤ 1) :
    (rate u δ c / 2)^2 * σ.mean (fun i => (action ν L g i)^2) ≤
       2*h^2 + 4*(3*exp (2*C u δ)) := by
  have hh (i : W) := square (x := action ν L g i)
    (div_nonneg H.positive.le (by norm_num : (0:ℝ) ≤ 2)) d.nn
  simp only [show 2*(rate u δ c/2) = rate u δ c by ring, mul_pow] at hh
  have hv := σ.mean_mono hh
  rw [Weights.mean_scale,Weights.mean_add,Weights.mean_const,Weights.mean_scale] at hv
  have he := (d.change (fun i => rate u δ c * |action ν L g i|)).trans (H.row_exp hg)
  linarith only [hv,he]

theorem weighted {r : W → ℝ} (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1)
    {ρ : Weights V} (ha : AC ρ ν) :
    (c/2)*ρ.mean (adjoint σ L r) ≤ h + B u δ ρ ν + 3 := by
  have hB : 0 ≤ B u δ ρ ν := mul_nonneg H.const.le (add_nonneg zero_le_one (nonneg ha))
  let f := fun i => (c/2)*ρ.mean (L i)-B u δ ρ ν
  have h1 := (d.change f).trans (H.exponential ρ ha)
  have h2 (i) : (c/2)*(ρ.mean (L i)*r i) ≤ h+B u δ ρ ν+exp (f i-h) := by
    have hp : 0 ≤ h+B u δ ρ ν+exp (f i-h) := add_nonneg (add_nonneg d.nn hB) (exp_pos _).le
    have hc : (c/2)*ρ.mean (L i) ≤ h+B u δ ρ ν+exp (f i-h) := by
      have hd := add_one_le_exp (f i-h)
      unfold f at *
      linarith only [hd]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hc (hr i).1).trans (mul_le_of_le_one_right hp (hr i).2)
  unfold adjoint
  rw [ρ.mean_comm σ (fun y i => L i y * r i)]
  simp_rw [Weights.mean_right ρ]
  rw [← Weights.mean_scale]
  apply (σ.mean_mono h2).trans
  rw [Weights.mean_add,Weights.mean_const]
  exact add_le_add le_rfl h1

theorem mgf {r : W → ℝ} (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) :
    ν.mean (fun y => exp (adjoint σ L r y / scale u δ c)) ≤ exp (logBound u δ h) := by
  apply dual
  intro ρ ha
  have hp := H.const
  have hc := H.param
  have ht := H.weighted d hr ha
  unfold B at ht
  simp only [scale,div_eq_mul_inv,Weights.mean_right]
  unfold logBound
  field_simp
  linarith only [ht]

end Restricted
end Subthree.Ent

