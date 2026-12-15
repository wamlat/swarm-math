import Subthree.CoupledBlocks

/-! Move the selector to the new block and prove exchangeability of
its quadratic coordinates. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

open ProbabilityTheory Finset GammaLaw Coupling
namespace Append
variable {n k : ℕ} (G : Frame (n+(k+1))) (r : Rule (State n))

def H (w : G.Ω) := r.K (sample G w)

lemma measurable_H : Measurable (H G r) := r.meas.comp (sample_meas G)

lemma bound (w : G.Ω) : H G r w ∈ Icc (0:ℝ) 1 := r.bound _

lemma finite_H : Integrable (H G r) G.μ := by
  refine Integrable.of_bound (measurable_H G r).aestronglyMeasurable 1 (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (bound G r w).1]
  exact (bound G r w).2

lemma mul_U (i : Fin (n+(k+1))) : Integrable (fun w => H G r w * G.U i w) G.μ :=
  r.finite_mul (sample_meas G) ((G.lp_U i).integrable (by norm_num))

lemma mul_Z : Integrable (fun w => H G r w * G.Z w) G.μ :=
  r.finite_mul (sample_meas G) (G.lp_Z.integrable (by norm_num))

lemma orthogonal : (∫ w, H G r w * G.Z w ∂G.μ) = 0 := by
  let divide := fun v : Fin (n+(k+1)) → ℝ =>
    ((fun i => v (Fin.castAdd (k+1) i)),fun j => v (Fin.natAdd n j))
  have hd : Measurable divide := by unfold divide; fun_prop
  have hi : IndepFun (H G r) G.Z G.μ :=
    G.separate.comp (r.meas.comp (join_meas.comp hd)) measurable_id
  rw [hi.integral_fun_mul_eq_mul_integral (measurable_H G r).aestronglyMeasurable
    G.measZ.aestronglyMeasurable,G.mean_Z,mul_zero]

def cross (i : Fin (k+1)) := ∫ w, H G r w * G.U (Fin.natAdd n i) w ∂G.μ

theorem exchange (i j : Fin (k+1)) : cross G r i = cross G r j := by
  let e := Equiv.swap i j
  let f := fun y : Block n k => r.K (join y) * (1-(y.2 i)^2)
  have hf : Measurable f :=
    (r.meas.comp join_meas).mul (measurable_const.sub
      (((measurable_pi_apply i).comp measurable_snd).pow_const 2))
  have he : G.μ.map (rotate e ∘ parts G) = G.μ.map (parts G) := by
    rw [← Measure.map_map (rotate_meas e) (parts_meas G),parts_dist,rotate_dist]
  change (∫ w, f (parts G w) ∂G.μ) = _
  rw [← integral_map (parts_meas G).aemeasurable hf.aestronglyMeasurable,
    ← he,integral_map ((rotate_meas e).comp (parts_meas G)).aemeasurable
      hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with w
  dsimp only [f,Function.comp_apply]
  rw [invariant]
  simp only [rotate,Function.comp_apply,e,Equiv.swap_apply_left]
  rfl

def action (c v : ℝ) (a : Fin n → ℝ) (x : State n) :=
  c + v * x.2 + ∑ i, a i * (1-(x.1 i)^2)

lemma action_meas (c v : ℝ) (a : Fin n → ℝ) : Measurable (action c v a) := by
  unfold action; fun_prop

def Matches {p : Profile} (G : Frame (p.n+(k+1))) (r : Rule (State p.n)) (d : ℝ) :=
  ∀ c v a, (∫ w, H G r w * action c v a (sample G w) ∂G.μ) =
    d * (c + v*p.b + ∑ i, a i * p.θ i)

theorem rules {p : Profile} {d : ℝ} (s : Selection p d) :
    ∃ r : Rule (State p.n), ∀ k : ℕ, ∀ G : Frame (p.n+(k+1)), Matches (p := p) G r d := by
  obtain ⟨r,hr⟩ := Rule.condition s.mean.1 s.range s.G.pair_measurable
  use r
  intro k G c v a
  have h := s.cross c v a
  have he : s.G.μ.map s.G.pair = G.μ.map (sample G) := by rw [s.G.pair_law,sample_law]
  exact (r.transport s.G.pair_measurable (sample_meas G) he _ (action_meas c v a)).trans
    ((hr _ (action_meas c v a) h.1).trans h.2)

end Append
end Subthree.Regular
