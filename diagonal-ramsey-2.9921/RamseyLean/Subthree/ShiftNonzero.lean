import Subthree.ShiftDecay
import Subthree.CauchyInverse

/-! Nonvanishing on every open real interval follows from Fourier
inversion at zero frequency and analytic continuation. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

open Turns

open scoped FourierTransform ComplexConjugate
variable {s : ℝ} {A : ℝ → ℂ}

lemma line_neg (s u : ℝ) : line s (-u) = conj (line s u) := by
  simp [line]

lemma shift_real (h : ∀ u, A (-u) = conj (A u)) (s : ℝ) (k : ℕ) (x : ℝ) :
    conj (shifted s A k x) = shifted s A k x := by
  unfold shifted
  rw [← integral_conj]
  refine Eq.trans ?_ (integral_neg_eq_self (waveFn s A k x) volume)
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by
    simp only [waveFn,h,line_neg,map_mul,map_pow,← Complex.exp_conj,Complex.conj_ofReal]

lemma shift_fourier (hs : s ∈ Ico (0:ℝ) 1) (A : ℝ → ℂ) (k : ℕ) (v : ℝ) :
    let x := -2*π*v/(1-s)
    shifted s A k x = Complex.exp ((base s*x:ℝ):ℂ) *
      𝓕 (fun u => A u * line s u ^ k) v := by
  let x := -2*π*v/(1-s)
  have hx : (1-s)*x = -2*π*v := mul_div_cancel₀ _ (sub_pos.mpr hs.2).ne'
  change shifted s A k x = Complex.exp ((base s*x:ℝ):ℂ) * _
  rw [shifted,Real.fourier_real_eq_integral_exp_smul,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by
    have he : line s u * (x:ℂ) = ((base s*x:ℝ):ℂ) + ((-2*π*u*v:ℝ):ℂ)*Complex.I := by
      have h₁ : (1-s)*u*x = -2*π*u*v := by linarith only [congrArg (fun w => w*u) hx]
      rw [show -2*π*u*v = (1-s)*u*x from h₁.symm,line]
      push_cast
      ring
    simp only [waveFn,he,Complex.exp_add,smul_eq_mul]
    ring

namespace Signal
variable (h : Signal s A)
include h

lemma not_zero (ha : A 0 ≠ 0) (k : ℕ) (hz : ∀ x : ℝ, shifted s A k x = 0) : False := by
  let f := fun u => A u * line s u ^ k
  have he : 𝓕 f = 0 := by
    ext v
    have e := shift_fourier h.valid A k v
    dsimp only at e
    rw [hz] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (Complex.exp_ne_zero _)
  have hi : Integrable (𝓕 f) := by rw [he]; exact integrable_zero _ _ _
  have hc : Continuous f := by
    have := h.cont
    unfold f line
    fun_prop
  have ho := (h.moment k).fourierInv_fourier_eq hi (v := 0) hc.continuousAt
  change 𝓕⁻ (𝓕 f) 0 = f 0 at ho
  rw [he,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at ho
  simp only [Pi.zero_apply,smul_zero,integral_zero] at ho
  have h₀ : line s 0 ≠ 0 := fun e => (base_pos h.valid).ne' (by rw [← line_re s 0,e,Complex.zero_re])
  exact mul_ne_zero ha (pow_ne_zero _ h₀) ho.symm

lemma nonzero (ha : A 0 ≠ 0) (hs : ∀ u, A (-u) = conj (A u))
    (k : ℕ) {S : Set ℝ} (ho : IsOpen S) (hn : S.Nonempty) :
    ∃ t ∈ S, (shifted s A k t).re ≠ 0 := by
  by_contra! hz
  have he (x : ℝ) (hx : x ∈ S) : shifted s A k x = 0 := by
    have hi := congrArg Complex.im (shift_real hs s k x)
    rw [Complex.conj_im] at hi
    exact Complex.ext (hz x hx) (by rw [Complex.zero_im]; linarith only [hi])
  obtain ⟨t,ht⟩ := hn
  have ht' : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] t) (𝓝[≠] (t:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(Complex.continuous_ofReal.tendsto t).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using hx
  have hh : Set.EqOn (shifted s A k) (fun _ => 0) Set.univ := by
    apply (h.analytic k).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      isPreconnected_univ (Set.mem_univ (t:ℂ))
    apply ht'.frequently
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ht)] with x hx
    exact he x hx
  exact h.not_zero ha k (fun x => hh (Set.mem_univ _))

end Signal

end Kernel

end Subthree.Marginal.Extreme
