import Subthree.ResidualTails

/-! Convert the squared direction tail into bounds on all even moments, including tests of arbitrary length. -/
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

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {q p : W → G}

def factor := 2*(1+2*(2*exp 1))

lemma factor_pos : 0 < factor := by unfold factor; positivity

lemma Best.unit (h : Best μ q a z) (ha : 0 < a) {v : G} (hv : ‖v‖ ≤ 1) (s : ℕ) :
    μ.mean (fun i => ⟪v,noise μ z q i⟫^(2*s)) ≤ (factor*s/a)^s := by
  rcases Nat.eq_zero_or_pos s with rfl|hs
  · simp [Weights.mean_const]
  have hu := Weighted.from_tail ha (h.squared ha.le hv)
  have hv' : μ.mean (fun i => exp (a/2 * |⟪v,noise μ z q i⟫^2|)) ≤ 1+2*(2*exp 1) := by
    simpa only [abs_pow,sq_abs] using hu
  have hb := Weighted.moment_of_exp (half_pos ha) hv' s
  simp only [abs_pow,sq_abs,← pow_mul] at hb
  apply hb.trans
  rw [Weighted.momentBound,factor,show 2 * (1 + 2*(2*exp 1)) * s / a =
    (s:ℝ) * (1 + 2*(2*exp 1)) / (a/2) by ring,div_pow _ (a/2),mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh : (s.factorial : ℝ) ≤ (s:ℝ)^s := by exact_mod_cast Nat.factorial_le_pow s
  exact mul_le_mul hh (le_self_pow₀ (le_add_of_nonneg_right (by positivity)) hs.ne')
    (by positivity) (by positivity)

theorem Best.moments (h : Best μ q a z) (ha : 0 < a) (v : G) (s : ℕ) :
    μ.mean (fun i => ⟪noise μ z q i,v⟫^(2*s)) ≤ (factor*s*‖v‖^2/a)^s := by
  let u := ‖v‖⁻¹ • v
  have hv : ‖u‖ ≤ 1 := by
    rw [show u = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)
  have he : ‖v‖ • u = v := by
    by_cases hz : v = 0
    · simp [hz,u]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) v
  have hi (i : W) : ⟪noise μ z q i,v⟫ = ‖v‖ * ⟪u,noise μ z q i⟫ := by
    rw [← real_inner_smul_left,he,real_inner_comm]
  simp only [hi,mul_pow,pow_mul ‖v‖,Weights.mean_scale]
  apply (mul_le_mul_of_nonneg_left (h.unit ha hv s) (by positivity : 0 ≤ (‖v‖^2)^s)).trans_eq
  rw [← mul_pow]
  ring


end Partition

end Quad
end Subthree.Frob
