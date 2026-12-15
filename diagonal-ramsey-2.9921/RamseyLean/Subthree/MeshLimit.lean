import Subthree.LogMesh

/-! Limit of the interlacing products over finer uniform partitions. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def width (a b : ℝ) (n : ℕ) := (b-a)/((n:ℝ)+1)

lemma mesh_end (a b : ℝ) (n : ℕ) : a+((n+1:ℕ):ℝ)*width a b n = b := by
  rw [width,Nat.cast_succ,mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]
  ring

lemma mesh_width {a b : ℝ} (h : a ≤ b) (n : ℕ) : 0 ≤ width a b n :=
  div_nonneg (sub_nonneg.mpr h) (by positivity)

variable {a b r : ℝ}

lemma mesh_limit (hr : r ∈ Icc (0:ℝ) 1) (h : a ≤ b) (u : ℝ) :
    Tendsto (fun n : ℕ => mesh a r (width a b n) (n+1) u) atTop
      (𝓝 ((r:ℂ)*(logLine u a - logLine u b))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (show Tendsto (fun n => Kernel.damping n * (u^2*(b-a)^2)) atTop (𝓝 0) from
      by simpa only [zero_mul] using Kernel.vanishes.mul_const (u^2*(b-a)^2))
  have he := mesh_error hr (mesh_width h n) a u (n+1)
  rw [mesh_end] at he
  rw [dist_eq_norm]
  apply he.trans_eq
  rw [width,Nat.cast_succ,Kernel.damping]
  field_simp

def increment (a b r u : ℝ) :=
  Complex.exp ((r:ℂ)*(logLine u a - logLine u b))

theorem fractional (hr : r ∈ Icc (0:ℝ) 1) (h : a ≤ b) :
    Approx a b (increment a b r) := by
  refine ⟨fun n u => Complex.exp (mesh a r (width a b n) (n+1) u),?_,?_⟩
  · intro n
    have he := mesh_factors hr (mesh_width h n) a (n+1)
    rwa [mesh_end] at he
  intro u
  exact Complex.continuous_exp.continuousAt.tendsto.comp (mesh_limit hr h u)


end Inverse

end Subthree.Marginal.Extreme
