module

public import Overlaps.Pointwise
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The sharpness remark after the pointwise bound. This file is independent
of the Ramsey argument and allows arbitrary probability spaces. -/

@[expose] public section
noncomputable section
namespace Overlaps.Sharpness
open Real MeasureTheory Filter Param Finset

def partialSinh (n : ℕ) (z : ℝ) :=
  ∑ i ∈ range n, z ^ (2*i+1) / (Nat.factorial (2*i+1) : ℝ)

lemma partial_mono {x : ℝ} (hx : 0 ≤ x) : Monotone fun n => partialSinh n x := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [partialSinh,sum_range_succ]
  exact le_add_of_nonneg_right (by positivity)

lemma partial_nn {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ partialSinh n x :=
  sum_nonneg fun _ _ => by positivity

lemma partial_le (n : ℕ) (x : ℝ) : partialSinh n |x| ≤ 2 * exp x - partialSinh n x := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    have he : partialSinh n x ≤ sinh x :=
      ge_of_tendsto (Real.hasSum_sinh x).tendsto_sum_nat
        ((eventually_ge_atTop n).mono fun i hi => partial_mono hx hi)
    rw [Real.sinh_eq] at he
    linarith [Real.exp_pos (-x),Real.exp_pos x]
  · rw [abs_of_nonpos hx]
    have h : partialSinh n (-x) = -partialSinh n x := by
      unfold partialSinh
      rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [Odd.neg_pow (show Odd (2*i+1) from ⟨i,rfl⟩),neg_div]
    rw [h]
    linarith [Real.exp_pos x]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}

/-- Nonnegative odd moments control the negative exponential tail. -/
theorem exp_abs (hp : ∀ i : ℕ, Integrable (fun ω => X ω ^ i) μ ∧
    0 ≤ ∫ ω, X ω ^ i ∂μ) (hx : Integrable (fun ω => exp (X ω)) μ) :
    Integrable (fun ω => exp |X ω|) μ := by
  have hX : Integrable X μ := by simpa using (hp 1).1
  have hs (i : ℕ) : Integrable (fun ω => partialSinh i (X ω)) μ :=
    integrable_finsetSum _ fun j _ => (hp (2*j+1)).1.div_const _
  have ht (i : ℕ) : Integrable (fun ω => partialSinh i |X ω|) μ := by
    unfold partialSinh
    refine integrable_finsetSum _ fun j _ => ?_
    simp_rw [← abs_pow]
    exact (hp (2*j+1)).1.abs.div_const _
  have hu (i : ℕ) : (∫ ω, partialSinh i |X ω| ∂μ) ≤ 2 * ∫ ω, exp (X ω) ∂μ := by
    have hi := integral_mono (ht i) ((hx.const_mul 2).sub (hs i)) (fun ω => partial_le i (X ω))
    simp only [Pi.sub_apply] at hi
    rw [integral_sub (hx.const_mul 2) (hs i),integral_const_mul] at hi
    apply hi.trans
    apply sub_le_self
    unfold partialSinh
    rw [integral_finsetSum _ (fun j _ => (hp (2*j+1)).1.div_const _)]
    refine sum_nonneg fun j _ => ?_
    rw [integral_div]
    exact div_nonneg (hp _).2 (by positivity)
  have hsinh : Integrable (fun ω => sinh |X ω|) μ := by
    refine ⟨Real.continuous_sinh.comp_aestronglyMeasurable hX.abs.1,?_⟩
    have hnn (x : ℝ) : 0 ≤ sinh |x| := by
      rw [sinh_eq]
      exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_self (abs_nonneg _)))) zero_le_two
    apply (hasFiniteIntegral_iff_ofReal (ae_of_all μ fun ω => hnn (X ω))).mpr
    have hlim := lintegral_tendsto_of_tendsto_of_monotone
      (f := fun n ω => ENNReal.ofReal (partialSinh n |X ω|))
      (F := fun ω => ENNReal.ofReal (sinh |X ω|))
      (fun i => (ht i).1.aemeasurable.ennreal_ofReal)
      (ae_of_all μ fun ω _ _ h => ENNReal.ofReal_le_ofReal (partial_mono (abs_nonneg _) h))
      (ae_of_all μ fun ω => ENNReal.tendsto_ofReal (Real.hasSum_sinh |X ω|).tendsto_sum_nat)
    refine lt_of_le_of_lt (le_of_tendsto hlim (Eventually.of_forall fun i => ?_))
      (ENNReal.ofReal_lt_top (r := 2 * ∫ ω, exp (X ω) ∂μ))
    rw [← ofReal_integral_eq_lintegral_ofReal (ht i) (ae_of_all μ fun ω => partial_nn (abs_nonneg _) i)]
    exact ENNReal.ofReal_le_ofReal (hu i)
  refine ((hsinh.const_mul 2).add (integrable_const (1:ℝ))).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable hX.abs.1) (ae_of_all μ fun ω => ?_)
  change ‖exp |X ω|‖ ≤ 2 * sinh |X ω| + 1
  rw [Real.norm_of_nonneg (exp_pos _).le,Real.sinh_eq]
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (X ω)))]

/-- Finite mixed moments, all nonnegative. -/
def Mixed (μ : Measure Ω) (X Y : Ω → ℝ) := ∀ j k : ℕ,
  Integrable (fun ω => X ω ^ j * Y ω ^ k) μ ∧
  0 ≤ ∫ ω, X ω ^ j * Y ω ^ k ∂μ

omit [IsProbabilityMeasure μ] in
lemma Mixed.term (hm : Mixed μ X Y) (j k n : ℕ) :
    Integrable (fun ω => X ω ^ j * Y ω ^ k * (s*(X ω + Y ω))^n) μ ∧
    0 ≤ ∫ ω, X ω ^ j * Y ω ^ k * (s*(X ω + Y ω))^n ∂μ := by
  induction n generalizing j k with
  | zero => simpa using hm j k
  | succ n ih =>
    obtain ⟨ha,ha'⟩ := ih (j+1) k
    obtain ⟨hb,hb'⟩ := ih j (k+1)
    have he (x y : ℝ) : x ^ j * y ^ k * (s*(x+y))^(n+1) =
        s * (x ^ (j+1)*y^k*(s*(x+y))^n + x^j*y^(k+1)*(s*(x+y))^n) := by ring
    simp_rw [he]
    refine ⟨(ha.add hb).const_mul s,?_⟩
    rw [integral_const_mul,integral_add ha hb]
    exact mul_nonneg s_pos.le (add_nonneg ha' hb')

lemma cross_bound (x y : ℝ) : |x*y| * exp |s*(x+y)| ≤ 16 * (exp |x| + exp |y|) := by
  let z := max |x| |y|
  have hx : |x| ≤ z := le_max_left _ _
  have hy : |y| ≤ z := le_max_right _ _
  have hz := (abs_nonneg x).trans hx
  have hd : |s*(x+y)| ≤ z/2 := by
    rw [abs_mul,abs_of_pos s_pos]
    apply (mul_le_mul_of_nonneg_left (abs_add_le x y) s_pos.le).trans
    nlinarith only [mul_le_mul s_bounds.2.le (add_le_add hx hy)
      (add_nonneg (abs_nonneg x) (abs_nonneg y)) (by norm_num : (0:ℝ) ≤ 1/4)]
  have he : z ≤ 4*exp (z/4) := by linarith [add_one_le_exp (z/4)]
  have ha : exp z ≤ exp |x| + exp |y| := by
    rcases le_total |x| |y| with h|h <;> simp [z,max_eq_right h,max_eq_left h] <;> positivity
  rw [abs_mul]
  calc
    _ ≤ (4*exp (z/4)) * (4*exp (z/4)) * exp (z/2) :=
      mul_le_mul (mul_le_mul (hx.trans he) (hy.trans he) (abs_nonneg _) (hz.trans he))
        (exp_le_exp.mpr hd) (exp_pos _).le (by positivity)
    _ = 16 * exp z := by
      rw [show 4*exp (z/4) * (4*exp (z/4)) * exp (z/2) =
        16*(exp (z/4)*exp (z/4)*exp (z/2)) by ring,← exp_add,← exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by norm_num)

lemma series (x : ℝ) : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem Mixed.cross (hm : Mixed μ X Y) (hx : Integrable (fun ω => exp (X ω)) μ)
    (hy : Integrable (fun ω => exp (Y ω)) μ) :
    Integrable (fun ω => X ω * Y ω * exp (s*(X ω + Y ω))) μ ∧
    0 ≤ ∫ ω, X ω * Y ω * exp (s*(X ω + Y ω)) ∂μ := by
  have ix : Integrable X μ := by simpa using (hm 1 0).1
  have iy : Integrable Y μ := by simpa using (hm 0 1).1
  have ex := exp_abs (X := X) (fun i => by simpa using hm i 0) hx
  have ey := exp_abs (X := Y) (fun i => by simpa using hm 0 i) hy
  let z := fun ω => s * (X ω + Y ω)
  let u := fun ω => X ω * Y ω
  have hu : Integrable u μ := by simpa [u] using (hm 1 1).1
  have hz : Integrable z μ := (ix.add iy).const_mul _
  have hb : Integrable (fun ω => |u ω| * exp |z ω|) μ := by
    refine ((ex.add ey).const_mul (16:ℝ)).mono'
      (hu.abs.1.mul (Real.continuous_exp.comp_aestronglyMeasurable hz.abs.1)) (ae_of_all μ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ |u ω| * exp |z ω|)]
    exact cross_bound _ _
  refine ⟨hb.mono' (hu.1.mul (Real.continuous_exp.comp_aestronglyMeasurable hz.1))
    (ae_of_all μ fun ω => ?_),?_⟩
  · change ‖u ω * exp (z ω)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (le_abs_self _)) (abs_nonneg _)
  let f := fun (n : ℕ) ω => u ω * (z ω ^ n / n.factorial)
  let g := fun (n : ℕ) ω => |u ω| * (|z ω| ^ n / n.factorial)
  have hterm (n : ℕ) : Integrable (f n) μ ∧ 0 ≤ ∫ ω, f n ω ∂μ := by
    obtain ⟨ha,hb'⟩ := hm.term 1 1 n
    simp only [pow_one] at ha hb'
    simp only [f,← mul_div_assoc,integral_div]
    exact ⟨ha.div_const _,div_nonneg hb' (by positivity)⟩
  have hg (ω : Ω) : HasSum (fun n => g n ω) (|u ω| * exp |z ω|) :=
    (series |z ω|).mul_left _
  have hs : Integrable (fun ω => ∑' n, g n ω) μ := by
    simp_rw [fun ω => (hg ω).tsum_eq]
    exact hb
  have hdom (n : ℕ) : ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ g n ω :=
    ae_of_all μ fun ω => by simp [f,g,Real.norm_eq_abs]
  have hv := hasSum_integral_of_dominated_convergence (F := f)
    (f := fun ω => u ω * exp (z ω)) g (fun i => (hterm i).1.1) hdom
    (ae_of_all μ fun ω => (hg ω).summable) hs
    (ae_of_all μ fun ω => (series (z ω)).mul_left (u ω))
  exact HasSum.nonneg (fun i => (hterm i).2) hv

def lower (x y : ℝ) := 1 + (x+y+c*(x*y*exp (s*(x+y))))/h

def gain (x y : ℝ) := min (exp (psi h+x+t*y)) (exp (psi (t*h)+t*x+y))

lemma bound (x y : ℝ) : lower x y ≤ gain x y := by
  simpa [lower,gain,mul_assoc] using two_overlap_pointwise x y

theorem Mixed.mean_lower (hm : Mixed μ X Y) (hx : Integrable (fun ω => exp (X ω)) μ)
    (hy : Integrable (fun ω => exp (Y ω)) μ) :
    Integrable (fun ω => lower (X ω) (Y ω)) μ ∧
    1 ≤ ∫ ω, lower (X ω) (Y ω) ∂μ := by
  have hX : Integrable X μ ∧ 0 ≤ ∫ ω, X ω ∂μ := by simpa using hm 1 0
  have hY : Integrable Y μ ∧ 0 ≤ ∫ ω, Y ω ∂μ := by simpa using hm 0 1
  obtain ⟨hc,hc'⟩ := hm.cross hx hy
  have h1 : Integrable (fun ω => X ω + Y ω) μ := hX.1.add hY.1
  have h2 := h1.add (hc.const_mul c)
  have h3 := h2.div_const h
  simp only [Pi.add_apply] at h3
  refine ⟨(integrable_const 1).add h3,?_⟩
  unfold lower
  rw [integral_add (integrable_const 1) h3, integral_div,integral_add h1 (hc.const_mul c),
    integral_const_mul, integral_add hX.1 hY.1]
  simpa using (le_add_of_nonneg_right (a := (1:ℝ))
    (div_nonneg (add_nonneg (add_nonneg hX.2 hY.2) (mul_nonneg c_pos.le hc')) h_pos.le))

/-- The minimum may have infinite expectation, so the claim uses the
nonnegative integral and makes no extra integrability assumption on it. -/
theorem mean_gain (hm : Mixed μ X Y) (hx : Integrable (fun ω => exp (X ω)) μ)
    (hy : Integrable (fun ω => exp (Y ω)) μ) :
    1 ≤ ∫⁻ ω, ENNReal.ofReal (gain (X ω) (Y ω)) ∂μ := by
  obtain ⟨hi,hi'⟩ := hm.mean_lower hx hy
  have h1 := hi'.trans (integral_mono hi hi.pos_part fun ω => le_max_left _ _)
  have he := ENNReal.ofReal_le_ofReal h1
  rw [ENNReal.ofReal_one,ofReal_integral_eq_lintegral_ofReal hi.pos_part
    (ae_of_all μ fun ω => le_max_right _ _)] at he
  apply he.trans
  apply lintegral_mono
  intro ω
  exact ENNReal.ofReal_le_ofReal (max_le (bound _ _) (le_min (exp_pos _).le (exp_pos _).le))

lemma left_eq : gain (-a) 0 = 1 + (-a)/h := by
  apply le_antisymm
  · apply (min_le_left _ _).trans
    rw [mul_zero,add_zero,exp_normalize h _ h_pos,show h-1+ -a = 0 by unfold a;ring,exp_zero]
    unfold a
    have := h_pos
    field_simp
    linarith
  · simpa [lower] using bound (-a) 0

lemma right_eq : gain b 0 = 1 + b/h := by
  apply le_antisymm
  · apply (min_le_right _ _).trans
    rw [add_zero,exp_normalize (t*h) _ (mul_pos t_pos h_pos),
      show t*h-1+t*b = 0 by linarith [h_b],exp_zero]
    have := t_pos
    have := h_pos
    field_simp
    linarith [h_b]
  · simpa [lower] using bound b 0

/-- The law assigning mass p to (-a,0) and 1-p to (b,0) has mean zero,
nonnegative mixed moments and expected minimum exactly one. -/
theorem equality_case :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ p*(-a) + (1-p)*b = 0 ∧
      (∀ j k : ℕ, 0 ≤ p*((-a)^j * (0:ℝ)^k) + (1-p)*(b^j * (0:ℝ)^k)) ∧
      p*gain (-a) 0 + (1-p)*gain b 0 = 1 := by
  have ha := a_pos
  have hb := b_pos
  have hd : 0 < a+b := by positivity
  let p := b/(a+b)
  have hp : 0 < p := div_pos hb hd
  have hp' : p < 1 := (div_lt_one hd).mpr (by linarith)
  have hm : p*(-a) + (1-p)*b = 0 := by unfold p; field_simp; ring
  refine ⟨p,hp,hp',hm,?_,?_⟩
  · intro j k
    rw [← mul_assoc,← mul_assoc,← add_mul]
    apply mul_nonneg _ (by positivity)
    cases j with
    | zero => simp
    | succ j =>
      have hx : (-a)^j ≤ b^j := by
        have he : |(-a)^j| ≤ b^j := by
          rw [abs_pow,abs_neg,abs_of_pos ha]
          exact pow_le_pow_left₀ ha.le a_lt_b.le _
        exact (abs_le.mp he).2
      rw [pow_succ,pow_succ]
      nlinarith only [congrArg (fun w => w*b^j) hm, mul_le_mul_of_nonneg_left hx
        (mul_pos hp ha).le]
  · rw [left_eq,right_eq]
    have := h_pos
    field_simp
    linarith

end Overlaps.Sharpness
