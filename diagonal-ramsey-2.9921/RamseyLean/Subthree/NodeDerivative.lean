import Subthree.MixedBound

/-! Evaluate the repeated-node integrals by an endpoint identity. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

variable {z : ℂ} {c v : ℝ}

lemma node_deriv (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivAt (node z c) (z / den z (v*c)^2) v := by
  have h := hasDerivAt_id' (v:ℂ)
  have hn : 1-(v:ℂ)*c*z ≠ 0 := by
    simpa [den] using Kernel.ne hz (inside hv hc)
  have he := (h.mul_const z).div ((((h.mul_const (c:ℂ)).mul_const z)).const_sub 1) hn
  convert he.comp_ofReal using 1
  · funext t; simp [node,den]
  simp only [den,Complex.ofReal_mul]
  congr 1
  ring

lemma node_algebra (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) :
    (v:ℂ)*(z / den z (v*c)^2) = node z c v + c * node z c v^2 := by
  unfold node
  field_simp [Kernel.ne hz (inside hv hc)]
  unfold den
  push_cast
  ring

def boundary (z : ℂ) (c : ℝ) (n : ℕ) (v : ℝ) :=
  z * ((v:ℂ)*node z c v ^ (n+1))

lemma repeated (z : ℂ) (c : ℝ) (n : ℕ) (v : ℝ) :
    product z (List.replicate n c) v = node z c v ^ n := by simp [product]

lemma boundary_deriv (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (n : ℕ) :
    HasDerivAt (boundary z c n)
      (((n:ℂ)+2)*(z*product z (List.replicate (n+1) c) v) +
       (((n:ℂ)+1)*c)*(z*product z (List.replicate (n+2) c) v)) v := by
  have hh : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 v := (hasDerivAt_id' (v:ℂ)).comp_ofReal
  convert (hh.mul ((node_deriv hz hc hv).pow (n+1))).const_mul z using 1
  · rfl
  simp only [repeated,pow_succ,Nat.add_sub_cancel,Pi.pow_apply,Nat.cast_add,Nat.cast_one]
  linear_combination -(z*((n:ℂ)+1)*node z c v ^ n) * node_algebra hz hc hv


end Cells

end Sampling

end Subthree.Marginal.Extreme
