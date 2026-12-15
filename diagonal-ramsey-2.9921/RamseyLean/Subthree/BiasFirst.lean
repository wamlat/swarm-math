import Subthree.BiasWeighted

/-! The Gaussian exponential tilt has a subquadratic first count moment because the counts have every exponential moment. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}

lemma PairLaw.linear_bound (h : PairLaw ν N Z v) {u : ℝ} (hu : 0 < u) (t A : ℝ) :
    tilted ν N Z v 1 t ≤ A + u⁻¹*(mgf N ν (2*u) + exp (-2*u*A)*exp (v*t^2)) := by
  have hm : Integrable (weight Z v t) ν := (h.regular.exp_int t).div_const _
  have hi := (h.regular.weight_lp v t).integrable_sq
  have hn := h.count.exp_int (2*u)
  have hg := hi.const_mul (exp (-2*u*A))
  have he := integral_mono (h.tilted_int 1 t) ((hm.const_mul A).add
    ((hn.add hg).const_mul u⁻¹)) (fun ω => by
      simp only [pow_one,Pi.add_apply]
      exact weighted_linear hu (weight_pos Z v t ω).le _ _)
  rw [integral_add' (hm.const_mul _) ((hn.add hg).const_mul _),
    integral_const_mul,h.weight_mean,mul_one,integral_const_mul,integral_add' hn hg,
    integral_const_mul,h.weight_square] at he
  exact he

theorem PairLaw.first_small (h : PairLaw ν N Z v) : Small (tilted ν N Z v 1) := by
  intro ε hε
  let u := (v+1)/ε
  have hu : 0 < u := div_pos (by linarith [h.variance]) hε
  refine ⟨u⁻¹*(mgf N ν (2*u)+1),fun t => ?_⟩
  have he : exp (-2*u*(ε*t^2))*exp (v*t^2) ≤ 1 := by
    rw [← exp_add,exp_le_one_iff]
    have hh : -2*u*(ε*t^2)+v*t^2 = -(v+2)*t^2 := by
      unfold u
      field_simp
      ring
    rw [hh]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [h.variance]) (sq_nonneg _)
  apply (h.linear_bound hu t (ε*t^2)).trans
  rw [add_comm (ε*t^2)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right he _) (inv_pos.mpr hu).le) _

end Subthree.Frob.Loeb.Bias
