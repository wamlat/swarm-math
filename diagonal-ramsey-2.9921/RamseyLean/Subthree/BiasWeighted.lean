import Subthree.BiasEnvelope

/-! The normalized moments are nonnegative and each is bounded by any positive multiple of its successor plus a constant. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}

def tilted (ν : Measure Ω) (N Z : Ω → ℝ) (v : ℝ) (r : ℕ) (t : ℝ) :=
  ∫ ω, N ω ^ r * weight Z v t ω ∂ν

lemma PairLaw.base (h : PairLaw ν N Z v) (t : ℝ) : tilted ν N Z v 0 t = 1 := by
  simp only [tilted,pow_zero,one_mul,h.weight_mean]

lemma PairLaw.positive (h : PairLaw ν N Z v) (r : ℕ) (t : ℝ) :
    0 ≤ tilted ν N Z v r t :=
  integral_nonneg fun ω => mul_nonneg (pow_nonneg (h.nonneg ω) _) (weight_pos _ _ _ _).le

lemma PairLaw.tilted_int (h : PairLaw ν N Z v) (r : ℕ) (t : ℝ) :
    Integrable (fun ω => N ω ^ r * weight Z v t ω) ν :=
  (h.count.lp r).integrable_mul (h.regular.weight_lp v t)

lemma PairLaw.below (h : PairLaw ν N Z v) (r : ℕ) :
    Below (tilted ν N Z v r) (tilted ν N Z v (r+1)) := by
  intro δ hd
  refine ⟨(δ⁻¹)^r,fun t => ?_⟩
  have hi := (h.regular.exp_int t).div_const (exp (v*t^2/2))
  have hm : Integrable (weight Z v t) ν := hi
  have he := integral_mono (h.tilted_int r t) ((hm.const_mul ((δ⁻¹)^r)).add
    ((h.tilted_int (r+1) t).const_mul δ)) (fun ω => by
      have hx := mul_le_mul_of_nonneg_right (weighted_power (h.nonneg ω) hd r)
        (weight_pos Z v t ω).le
      rwa [add_mul,mul_assoc δ] at hx)
  simp only [Pi.add_apply] at he
  rw [integral_add (hm.const_mul _) ((h.tilted_int _ _).const_mul _),
    integral_const_mul,integral_const_mul,h.weight_mean,mul_one] at he
  exact he

end Subthree.Frob.Loeb.Bias
