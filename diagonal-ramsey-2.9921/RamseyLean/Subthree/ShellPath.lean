import Subthree.LevelCompact

/-! Simultaneous variations of the active selector and the dual
coefficients. -/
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

def speed (i : Fin m) := v i / S.alpha i
def linear (c d : ℝ) (i : Fin m) :=
  -(c*S.h/d) * S.alpha i * ∫ Y, Y i * S.shift v Y ∂S.level.law
def quadraticTerm (c d : ℝ) (i : Fin m) :=
  -(c*S.h/d) * S.alpha i / (2*S.r) * ∫ Y, Y i * (S.shift v Y)^2 ∂S.level.law

lemma speed_eq (i) : S.speed v i / (1 + S.t*C.a i) = v i := by
  rw [speed,alpha,div_inv_eq_mul,mul_div_cancel_right₀ _ (S.denom i).ne']

lemma shift_one (i) : Integrable (fun Y => Y i * S.shift v Y) S.level.law :=
  S.level.continuous_int ((continuous_apply _).mul (S.shift_cont _))

lemma shift_two (i) : Integrable (fun Y => Y i * (S.shift v Y)^2) S.level.law :=
  S.level.continuous_int ((continuous_apply _).mul ((S.shift_cont _).pow _))

lemma path (h : S.Optimal d) (hc : 0 < c) (he : S.Safe v c e) :
    pick d (S.varied v hc he) = fun i => Path.bend (S.w i)
      (S.linear v c d i) (S.quadraticTerm v c d i) e := by
  ext i
  have hu (Y : Fin m → ℝ) : S.alpha i * Y i * S.pulse v e Y =
      (S.alpha i * e)*(Y i * S.shift v Y) +
      (S.alpha i * e^2/(2*S.r))*(Y i * (S.shift v Y)^2) := by unfold pulse; ring
  rw [S.changed v h hc he i]
  simp_rw [hu]
  rw [integral_add ((S.shift_one v i).const_mul _) ((S.shift_two v i).const_mul _),
    integral_const_mul,integral_const_mul,Path.bend,linear,quadraticTerm]
  ring

lemma optimum (h : S.Optimal d) (hc : c ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ e in 𝓝 (0:ℝ), dual S.t
      (fun i => Path.bend (S.w i) (S.linear v c d i) (S.quadraticTerm v c d i) e)
      (fun i => Path.move (C.a i) (S.speed v i) e) ≤ dual S.t S.w C.a := by
  filter_upwards [S.safe v hc.2,Path.nearby C.a (S.speed v) C.pos,
    Path.positive S.w (S.linear v c d) (S.quadraticTerm v c d) S.w_pos] with e he ha hw
  have hp (i) : 0 ≤ pick d (S.varied v hc.1 he) i := by
    rw [S.path v h hc.1 he]
    exact (hw i).le
  have hu := h.2.2 _ (S.preserves v h hc.1 he) hp
    (fun i => Path.move (C.a i) (S.speed v i) e) (fun i => (ha i).le)
  rw [S.path v h hc.1 he,S.moment h] at hu
  exact hu

theorem path_bound (h : S.Optimal d) (hc : c ∈ Ioo (0:ℝ) 1) :
    2 * ∑ i, (S.speed v i * S.linear v c d i + C.a i * S.quadraticTerm v c d i) ≤
      ∑ i, (v i)^2 := by
  have hu := Path.bound C.a (S.speed v) S.w (S.linear v c d) (S.quadraticTerm v c d)
    S.ht C.pos (S.optimum v h hc)
  simp only [S.speed_eq] at hu
  exact hu

end Shell
end Ellipsoid
end Subthree.Regular
