module

public import Overlaps.Powers

/-! Uniform convergence on fixed boxes, including the multiplicative errors. -/

@[expose] public section
noncomputable section
open Filter Topology Real
namespace Overlaps
open Param

/-- A limit with a moving base and an arbitrary sequence of exponents. -/
lemma moving_power {n : ℕ → ℕ} {z : ℕ → ℝ} {a : ℝ}
    (hz : Tendsto z atTop (𝓝 0))
    (ha : Tendsto (fun i => (n i : ℝ) * z i) atTop (𝓝 a)) :
    Tendsto (fun i => (1 + z i) ^ n i) atTop (𝓝 (exp a)) := by
  have hb : Tendsto (fun i => 1 + z i) atTop (𝓝 1) := by
    simpa only [add_zero] using hz.const_add 1
  have hp := hb.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have hl : Tendsto (fun i => (n i : ℝ) * z i / (1 + z i)) atTop (𝓝 a) := by
    have hv := ha.div hb one_ne_zero
    rw [div_one] at hv
    exact hv
  have hlog : Tendsto (fun i => (n i : ℝ) * log (1 + z i)) atTop (𝓝 a) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ha
    · filter_upwards [hp] with i hi
      change 0 < 1 + z i at hi
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply le_trans _ (one_sub_inv_le_log_of_pos hi)
      exact le_of_eq (by field_simp; ring)
    · filter_upwards [hp] with i hi
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith [log_le_sub_one_of_pos (show 0 < 1 + z i from hi)]
  apply hlog.rexp.congr'
  filter_upwards [hp] with i hi
  rw [Real.exp_nat_mul, Real.exp_log hi]

variable {m : ℕ → ℕ} {x y : ℕ → ℝ} {a b : ℝ}

lemma cast_L_limit (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => (L (m i):ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
    (show ∀ i, m i ≤ L (m i) from fun i => by unfold L; omega) hm)

lemma D_limit (hm : Tendsto m atTop atTop) (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun i => D (m i) (x i)) atTop (𝓝 (exp a)) := by
  have hz := hx.div_atTop (cast_L_limit hm)
  have ha : Tendsto (fun i => (L (m i):ℝ) * (x i / (L (m i):ℝ))) atTop (𝓝 a) := by
    simpa only [mul_div_cancel₀ _ (L_pos _).ne'] using hx
  apply (moving_power hz ha).congr'
  filter_upwards [hz.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with i hi
  change -1 < x i / (L (m i):ℝ) at hi
  unfold D
  rw [max_eq_left (by linarith : 0 ≤ 1 + x i / (L (m i):ℝ))]

lemma P_limit (hm : Tendsto m atTop atTop) (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun i => P (m i) (x i) (y i)) atTop (𝓝 (exp (s*(a+b)))) := by
  have hz := ((hx.add hy).const_mul (2*s)).div_atTop (cast_L_limit hm)
  apply moving_power hz
  have h : Tendsto (fun i => s*(x i+y i) - (2*s*(x i+y i)/(L (m i):ℝ))/2)
      atTop (𝓝 (s*(a+b))) := by
    simpa only [zero_div, sub_zero] using ((hx.add hy).const_mul s).sub (hz.div_const 2)
  apply h.congr'
  filter_upwards with i
  have hp := L_pos (m i)
  field_simp
  unfold L
  push_cast
  ring

namespace Profile
variable (q : Profile)

lemma U_limit (hm : Tendsto m atTop atTop) (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun i => q.U (m i) (x i) (y i)) atTop
      (𝓝 (1 + (a+b+q.coeff*a*b*exp (s*(a+b)))/q.height)) :=
  (((hx.add hy).add (((hx.const_mul q.coeff).mul hy).mul
    (P_limit hm hx hy))).div_const q.height).const_add 1

lemma gain_limit (hm : Tendsto m atTop atTop) (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun i => q.gain (m i) (x i) (y i)) atTop
      (𝓝 (min (exp (psi q.height+a+q.tilt*b)) (exp (psi (q.tilt*q.height)+q.tilt*a+b)))) := by
  simp only [exp_add]
  exact (((D_limit hm hx).const_mul _).mul (D_limit hm (hy.const_mul q.tilt))).min
    (((D_limit hm (hx.const_mul q.tilt)).const_mul _).mul (D_limit hm hy))

lemma perturbation_limit {d : ℕ → ℝ} (hd : ∀ n, |d n - 1| ≤ 1 / ((n:ℝ)+1)) :
    Tendsto d atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun i => abs_nonneg _) hd tendsto_one_div_add_atTop_nhds_zero_nat

/-- The exponent cutoff and both tolerances are independent of the pair
of entries. A violating sequence would have a convergent subsequence. -/
lemma on_box (M : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ m ≥ N, ∀ x y d e : ℝ, y ∈ q.second →
      |x| ≤ M → |y| ≤ M → |d-1| ≤ κ → |e-1| ≤ κ →
      q.U m x y ≤ q.gain m (d*x) (e*y) + r := by
  by_contra! h
  have hbad := fun n : ℕ => h n (1/((n:ℝ)+1)) (by positivity)
  choose m hm x y d e hy hx hy' hd he hlt using hbad
  have hpair : ∀ i, (x i,y i) ∈ Set.Icc (-M) M ×ˢ Set.Icc (-M) M :=
    fun i => ⟨abs_le.mp (hx i), abs_le.mp (hy' i)⟩
  obtain ⟨⟨a,b⟩, _, φ, hφ, hf⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hpair
  have hφ' := hφ.tendsto_atTop
  rw [nhds_prod_eq] at hf
  have h1 : Tendsto (x ∘ φ) atTop (𝓝 a) := hf.fst
  have h2 : Tendsto (y ∘ φ) atTop (𝓝 b) := hf.snd
  have h3 : b ∈ q.second := q.closed.mem_of_tendsto h2 (Eventually.of_forall fun i => hy (φ i))
  have h4 : Tendsto (m ∘ φ) atTop atTop := (tendsto_atTop_mono hm tendsto_id).comp hφ'
  have h5 : Tendsto (fun i => d (φ i) * x (φ i)) atTop (𝓝 a) := by
    have aux := ((perturbation_limit hd).comp hφ').mul h1
    rw [one_mul] at aux
    exact aux
  have h6 : Tendsto (fun i => e (φ i) * y (φ i)) atTop (𝓝 b) := by
    have aux := ((perturbation_limit he).comp hφ').mul h2
    rw [one_mul] at aux
    exact aux
  have H := le_of_tendsto_of_tendsto' ((q.gain_limit h4 h5 h6).add_const r)
    (q.U_limit h4 h1 h2) (fun i => (hlt (φ i)).le)
  linarith only [H, q.contact a b h3, hr]

end Profile
end Overlaps
