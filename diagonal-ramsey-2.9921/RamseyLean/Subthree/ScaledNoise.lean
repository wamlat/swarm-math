import Subthree.DirectionalNoise

/-! Return to fourth-root scaling for the quadratic generators, without increasing the set of active coordinates. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

namespace Partition
open Observe
variable [DecidableEq W] {z w : W → W} {v : Vec I} {C d a : ℝ}

variable {m k : ℕ} {η : ℝ}

def scaleUp (m : ℕ) (x : W → Vec I) (i : W) := √(√(m:ℝ)) • x i

omit [Fintype W] [DecidableEq W] in
lemma scale_length (m : ℕ) (x : W → Vec I) (i : W) :
    ‖scaleUp m x i‖^2 = √(m:ℝ) * ‖x i‖^2 := by
  rw [scaleUp,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]

lemma noise_support (μ : Weights W) (z : W → W) (h : Occupies x m k) :
    Occupies (scaleUp m (noise μ z x)) m k := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S,hS,fun i j hj => ?_⟩
  simp [scaleUp,noise,guess,average,Matrix.sum_apply,hs _ j hj]

omit [DecidableEq W] in
lemma scale_power (μ : Weights W) (m : ℕ) (x : W → Vec I) (v : Vec I) (s : ℕ) :
    μ.mean (fun i => ⟪scaleUp m x i,v⟫^(2*s)) =
      (√(m:ℝ))^s * μ.mean (fun i => ⟪x i,v⟫^(2*s)) := by
  simp only [scaleUp,real_inner_smul_left,mul_pow,pow_mul (√(√(m:ℝ))),
    Real.sq_sqrt (Real.sqrt_nonneg _),Weights.mean_scale]


end Partition

end Quad
end Subthree.Frob
