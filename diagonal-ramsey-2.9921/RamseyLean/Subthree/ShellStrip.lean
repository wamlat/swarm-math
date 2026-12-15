import Subthree.ShellBalance

/-! Use an angular displacement with a density correction. Inside
the strip the change in the selected density is constant along a
ray, including for negative displacements. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ}
namespace Ellipsoid
variable {C : Ellipsoid m}
namespace Shell
variable (S : Shell C)

open Box
variable {d : ℝ}

variable (v : Fin m → ℝ) {c e : ℝ}

def center := S.level.tau * ∑ i, v i
def shift (Y : Fin m → ℝ) := (S.center v - quadratic v Y)/2
def Y (p : Fin m → ℝ) (i : Fin m) := 2*S.r*p i/S.w i
def endAt (e : ℝ) (p : Fin m → ℝ) := S.r + e * S.shift v (S.Y p)
def strip (c e : ℝ) (p : Fin m → ℝ) (u : ℝ) :=
  (c * C.rho p S.r / C.rho p u) * (step (S.endAt v e p) u - step S.r u)

lemma Y_eq (x : Fin m → ℝ) : S.Y (Rescale.direction x) = S.level.point x := rfl

lemma Y_cont : Continuous S.Y := by unfold Y; fun_prop
lemma shift_cont : Continuous (S.shift v) := by unfold shift quadratic; fun_prop
lemma endAt_cont : Continuous (fun q : ℝ × (Fin m → ℝ) => S.endAt v q.1 q.2) :=
  continuous_const.add (continuous_fst.mul ((S.shift_cont v).comp (S.Y_cont.comp continuous_snd)))

lemma strip_meas (c e : ℝ) :
    Measurable (fun q : Space m => S.strip v c e q.1 q.2) := by
  have hm : Measurable (fun q : Space m => C.rho q.1 S.r) := by unfold rho rate; fun_prop
  have he : Measurable (fun q : Space m => S.endAt v e q.1) :=
    (S.endAt_cont v).measurable.comp (measurable_const.prodMk measurable_fst)
  exact ((measurable_const.mul hm).div C.rho_meas).mul
    ((Measurable.ite (measurableSet_le measurable_snd he) measurable_const measurable_const).sub
      (Measurable.ite (measurableSet_le measurable_snd measurable_const)
        measurable_const measurable_const))

def Safe (c e : ℝ) : Prop :=
  ∀ p ∈ Icc (0 : Fin m → ℝ) 1, 0 < S.endAt v e p ∧
    ∀ u, step (S.endAt v e p) u ≠ step S.r u →
      0 < u ∧ c*C.rho p S.r ≤ C.rho p u

lemma near (hc : c < 1) :
    ∀ᶠ u in 𝓝 S.r, ∀ p ∈ Icc (0 : Fin m → ℝ) 1, 0 < u ∧ c*C.rho p S.r ≤ C.rho p u := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro p _
  have he : 0 < C.rho p S.r - c*C.rho p S.r :=
    sub_pos.mpr (mul_lt_of_lt_one_left (C.rho_pos p S.hr) hc)
  have hf : ContinuousAt (fun q : ℝ × (Fin m → ℝ) =>
      C.rho q.2 q.1 - c*C.rho q.2 S.r) (S.r,p) := by
    have ha : ContinuousAt (fun q : ℝ × (Fin m → ℝ) => C.rate q.2) (S.r,p) :=
      by unfold rate; fun_prop
    have hu : ContinuousAt (fun q : ℝ × (Fin m → ℝ) => q.1) (S.r,p) := continuousAt_fst
    have hz : ContinuousAt (fun q : ℝ × (Fin m → ℝ) => S.r) (S.r,p) := continuousAt_const
    exact ((continuousAt_const.mul (ha.neg.mul hu).rexp).mul
      (hu.rpow_const (.inl S.hr.ne'))).sub
      (continuousAt_const.mul ((continuousAt_const.mul (ha.neg.mul hz).rexp).mul continuousAt_const))
  have hf' : ∀ᶠ q : ℝ × (Fin m → ℝ) in 𝓝 (S.r,p), 0 < q.1 :=
    continuousAt_fst.eventually (lt_mem_nhds S.hr)
  filter_upwards [hf',hf.eventually (lt_mem_nhds he)]
    with q hq hq'
  exact ⟨hq,(sub_pos.mp hq').le⟩

theorem safe (hc : c < 1) : ∀ᶠ e in 𝓝 (0:ℝ), S.Safe v c e := by
  obtain ⟨a,b,hr,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (S.near hc)
  have hh : ∀ᶠ e in 𝓝 (0:ℝ), ∀ p ∈ Icc (0 : Fin m → ℝ) 1, S.endAt v e p ∈ Ioo a b := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro p _
    exact ((S.endAt_cont v).continuousAt (x := (0,p))).eventually
      (isOpen_Ioo.mem_nhds (by simpa [endAt] using hr))
  filter_upwards [hh] with e he p hp
  have hq := he p hp
  refine ⟨(h hq p hp).1,?_⟩
  intro u hu
  apply h _ p hp
  unfold step at hu
  rcases hr with ⟨hr₁,hr₂⟩
  rcases hq with ⟨hq₁,hq₂⟩
  split at hu <;> split at hu <;> first | contradiction | constructor <;> linarith

end Shell
end Ellipsoid
end Subthree.Regular
