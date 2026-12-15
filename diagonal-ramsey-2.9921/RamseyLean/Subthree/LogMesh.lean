import Subthree.LogIncrement

/-! Approximants to a fractional increment along an interval.
Only a fraction of each subinterval is used. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def mesh (a r h : ℝ) (n : ℕ) (u : ℝ) :=
  ∑ i ∈ Finset.range n, logStep u (a+(i:ℝ)*h) r h

variable {a r h : ℝ}

lemma endpoint (a h : ℝ) (n : ℕ) :
    a+((n+1:ℕ):ℝ)*h = a+(n:ℝ)*h+h := by push_cast; ring

lemma mesh_error (hr : r ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h) (a u : ℝ) (n : ℕ) :
    ‖mesh a r h n u - (r:ℂ)*(logLine u a - logLine u (a+(n:ℝ)*h))‖ ≤ n*(u^2*h^2) := by
  induction n with
  | zero => simp [mesh]
  | succ n ih =>
    have he : mesh a r h (n+1) u - (r:ℂ)*(logLine u a - logLine u (a+((n+1:ℕ):ℝ)*h)) =
        (mesh a r h n u - (r:ℂ)*(logLine u a - logLine u (a+(n:ℝ)*h))) +
        (logStep u (a+(n:ℝ)*h) r h -
          (r:ℂ)*(logLine u (a+(n:ℝ)*h) - logLine u (a+(n:ℝ)*h+h))) := by
      rw [endpoint,mesh,sum_range_succ,mesh]
      ring
    rw [he,Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add ih (log_error hr hh u _))

lemma single_step (hr : r ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h) (a : ℝ) :
    Factors a (a+h) (fun u => Complex.exp (logStep u a r h)) := by
  have he : (fun u => Complex.exp (logStep u a r h)) =
      fun u => linear a u / linear (a+r*h) u := by
    funext u
    rw [logStep,logLine,logLine,Complex.exp_sub,Complex.exp_log (linear_ne _ _),
      Complex.exp_log (linear_ne _ _)]
  rw [he]
  exact Factors.ratio (le_add_of_nonneg_right (mul_nonneg hr.1 hh))
    (add_le_add_right (mul_le_of_le_one_left hh hr.2) _)

lemma mesh_factors (hr : r ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h) (a : ℝ) (n : ℕ) :
    Factors a (a+(n:ℝ)*h) (fun u => Complex.exp (mesh a r h n u)) := by
  induction n with
  | zero => simpa [mesh] using Factors.one (le_refl a)
  | succ n ih =>
    rw [endpoint]
    simp only [mesh,sum_range_succ,Complex.exp_add]
    exact ih.append (single_step hr hh _)


end Inverse

end Subthree.Marginal.Extreme
