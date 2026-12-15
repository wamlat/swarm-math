import Subthree.FourierIntegral

/-! Domination by the integrable Cauchy kernel gives continuity in
the finite problems and stability as the smoothing goes to zero. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

variable {r q : Range} (p : Form) {δ : ℝ} {n m : ℕ}

lemma limit_integrand (hr : r.C ≤ 1) (hq : q.C ≤ 1) {a b : ℕ → Action}
    {e f : Action} (ha : Converges r a e) (hb : Converges q b f)
    {i : ℕ → ℕ} (hi : Tendsto i atTop atTop) (u : ℝ) :
    Tendsto (fun j => integrand p (damping (i j)) (a j) (b j) u) atTop
      (𝓝 (integrand p 0 e f u)) := by
  have hh : Continuous (fun d => phase p d u) := by unfold phase; fun_prop
  have hv := hh.continuousAt.tendsto.comp (vanishes.comp hi)
  have he := ((K_limit p.hs hr ha u).add (K_limit p.ht hq hb (-u))).add hv
  exact (Complex.continuous_re.continuousAt.tendsto.comp he.cexp).const_mul (weight u)

theorem stable (hr : r.C ≤ 1) (hq : q.C ≤ 1) :
    Stable r q (fun n => objective p (damping n)) (objective p 0) := by
  intro i hi a b e f ha hb he hf
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence (fun u => weight u * exp (ceiling p r q))
  · exact fun j => (cont p hr hq (ha j) (hb j)).aestronglyMeasurable
  · exact weight_int.mul_const _
  · exact fun j => Eventually.of_forall (bound p hr hq (ha j) (hb j) (damping_pos (i j)).le)
  exact Eventually.of_forall (limit_integrand p hr hq he hf hi)

lemma continuous_point (hr : r.C ≤ 1) (hq : q.C ≤ 1) (u : ℝ) :
    ContinuousOn (fun x : ArrayV n × ArrayV m =>
      integrand p δ (act x.1) (act x.2) u) (allowed r n ×ˢ allowed q m) := by
  have ha := (K_cont (n := n) p.hs hr u).comp
    (continuous_fst.continuousOn (s := allowed r n ×ˢ allowed q m)) (fun _ hx => hx.1)
  have hb := (K_cont (n := m) p.ht hq (-u)).comp
    (continuous_snd.continuousOn (s := allowed r n ×ˢ allowed q m)) (fun _ hx => hx.2)
  exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
    (((ha.add hb).add (continuousOn_const (c := phase p δ u))).cexp))

theorem continuous_objective (hr : r.C ≤ 1) (hq : q.C ≤ 1) (hd : 0 ≤ δ) :
    ContinuousOn (fun x : ArrayV n × ArrayV m => objective p δ (act x.1) (act x.2))
      (allowed r n ×ˢ allowed q m) := by
  apply ContinuousOn.mul continuousOn_const
  apply continuousOn_of_dominated (bound := fun u => weight u * exp (ceiling p r q))
  · exact fun _ h => (cont p hr hq (control_act h.1) (control_act h.2)).aestronglyMeasurable
  · exact fun _ h => Eventually.of_forall (bound p hr hq (control_act h.1) (control_act h.2) hd)
  · exact weight_int.mul_const _
  exact Eventually.of_forall (continuous_point p hr hq)

end Kernel

end Subthree.Marginal.Extreme
