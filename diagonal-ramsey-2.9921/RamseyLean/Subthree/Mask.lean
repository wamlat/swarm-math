import Subthree.Density

/-! A direct entropy estimate for the masked product in (34.2).
There is no exceptional set in the finite statement. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real
variable {V W : Type} [Fintype V] [Fintype W] {μ σ : Weights W} {ν : Weights V}
  {L : W → V → ℝ} {u δ c h P a b l : ℝ} {f g d : V → ℝ}

structure Upper (ν : Weights V) (f : V → ℝ) (P a : ℝ) : Prop where
  pos : 0 < P
  nn : 0 ≤ a
  mean : ν.mean f = 0
  exp : ν.mean (fun y => Real.exp (f y/P)) ≤ Real.exp a

lemma Restricted.upper (H : Restricted μ ν L u δ c) (ds : Density σ μ h)
    {r : W → ℝ} (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) :
    Upper ν (adjoint σ L r) (scale u δ c) (logBound u δ h) := by
  have hp := H.const
  have hc := H.param
  have hh := ds.nn
  refine ⟨by unfold scale; positivity,by unfold logBound; positivity,?_,H.mgf ds hr⟩
  unfold adjoint
  rw [ν.mean_comm σ (fun y i => L i y * r i)]
  simp only [Weights.mean_right,H.centred,zero_mul,Weights.mean_const]

lemma weighted_pos (hF : Upper ν f P a) (hl : 0 ≤ l) (hd : ∀ i, d i ∈ Set.Icc 0 (exp l)) :
    ν.mean (fun i => max (f i) 0 * d i) ≤ P*((a+l)*ν.mean d+1) := by
  have hp := hF.pos
  have hh (i : V) :
      max (f i) 0 * d i ≤ P*((a+l)*d i + exp (f i/P-a)) := by
    have hv : 0 ≤ (a+l)*d i := mul_nonneg (add_nonneg hF.nn hl) (hd i).1
    rcases le_total (f i) 0 with he|he
    · rw [max_eq_right he,zero_mul]; positivity
    rw [max_eq_left he]
    have ht := mul_le_mul_of_nonneg_right (hd i).2 (exp_pos (f i/P-a-l)).le
    rw [← exp_add,add_sub_cancel] at ht
    have h1 : f i/P*d i ≤ (a+l)*d i+exp (f i/P-a) := by
      linarith only [ht,(hd i).1,mul_le_mul_of_nonneg_right
        (add_one_le_exp (f i/P-a-l)) (hd i).1]
    rw [← div_le_iff₀' hp,mul_div_right_comm]
    exact h1
  apply (ν.mean_mono hh).trans
  rw [Weights.mean_scale,Weights.mean_add,Weights.mean_scale]
  apply mul_le_mul_of_nonneg_left (add_le_add le_rfl _) hp.le
  simp only [Real.exp_sub,div_eq_mul_inv,Weights.mean_right]
  simpa only [mul_inv_cancel₀ (exp_pos _).ne',div_eq_mul_inv] using
    mul_le_mul_of_nonneg_right hF.exp (inv_pos.mpr (exp_pos a)).le

lemma absolute (hf : Upper ν f P a) :
    ν.mean (fun i => |f i|) ≤ 2*(P*(a+1)) := by
  have hh := weighted_pos hf (l := 0) le_rfl (d := fun _ => 1)
    (fun _ => ⟨zero_le_one,by simp⟩)
  simp only [mul_one,add_zero,Weights.mean_const] at hh
  have he (i : V) : |f i| = 2*max (f i) 0 - f i := by
    rcases le_total 0 (f i) with h|h
    · rw [abs_of_nonneg h,max_eq_left h];ring
    · rw [abs_of_nonpos h,max_eq_right h];ring
  simp only [he,Weights.mean_sub,Weights.mean_scale,hf.mean,sub_zero]
  linarith only [hh]

lemma mask_point {x y z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    |z*(x*y) - z*(max (-x) 0 * max (-y) 0)| ≤ max x 0 * |y| + max y 0 * |x| := by
  rw [← mul_sub,abs_mul,abs_of_nonneg hz.1]
  apply (mul_le_of_le_one_left (abs_nonneg _) hz.2).trans
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · simp only [max_eq_left hx,max_eq_left hy,max_eq_right (neg_nonpos.mpr hx),
      abs_of_nonneg hx,abs_of_nonneg hy,zero_mul,sub_zero,abs_of_nonneg (mul_nonneg hx hy)]
    exact le_add_of_nonneg_right (mul_nonneg hy hx)
  · simp only [max_eq_left hx,max_eq_right hy,max_eq_right (neg_nonpos.mpr hx),
      zero_mul,sub_zero,abs_mul,abs_of_nonneg hx,add_zero,le_refl]
  · simp only [max_eq_right hx,max_eq_left hy,max_eq_right (neg_nonpos.mpr hy),
      mul_zero,zero_mul,sub_zero,abs_mul,abs_of_nonneg hy,zero_add,mul_comm,le_refl]
  · simp [max_eq_right hx,max_eq_right hy,max_eq_left (neg_nonneg.mpr hx),
      max_eq_left (neg_nonneg.mpr hy)]

def cross (P a b l : ℝ) := P*((a+l)*(2*(P*(b+1)))+1)

lemma cross_bound (hf : Upper ν f P a) (hg : Upper ν g P b)
    (hl : 0 ≤ l) (hG : ∀ i, |g i| ≤ exp l) :
    ν.mean (fun i => max (f i) 0 * |g i|) ≤ cross P a b l := by
  apply (weighted_pos hf hl (d := fun i => |g i|) fun i => ⟨abs_nonneg _,hG i⟩).trans
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (absolute hg) (add_nonneg hf.nn hl)) le_rfl) hf.pos.le

theorem mask (hf : Upper ν f P a) (hg : Upper ν g P b) (hl : 0 ≤ l)
    (hF : ∀ i, |f i| ≤ exp l) (hG : ∀ i, |g i| ≤ exp l)
    (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) 1) :
    |ν.mean (fun i => d i*(f i*g i)) -
      ν.mean (fun i => d i*(max (-f i) 0 * max (-g i) 0))| ≤
      cross P a b l + cross P b a l := by
  rw [← Weights.mean_sub]
  apply le_trans _ (add_le_add (cross_bound hf hg hl hG) (cross_bound hg hf hl hF))
  rw [← Weights.mean_add,abs_le]
  constructor
  · have hh := ν.mean_mono (fun i => (abs_le.mp (mask_point (x := f i) (y := g i) (hd i))).1)
    simpa only [Weights.mean,mul_neg,Finset.sum_neg_distrib] using hh
  · exact ν.mean_mono (fun i => (abs_le.mp (mask_point (hd i))).2)

end Subthree.Ent

