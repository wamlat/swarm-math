import Subthree.FirstFailure

/-! Quadratic generators use vectors already scaled by the fourth
root of n. Directional estimates are stated as even moments. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

def Occupies (x : W → Vec I) (n k : ℕ) : Prop :=
  ∃ S : Finset I, S.card ≤ k*n ∧ ∀ w j, j ∉ S → x w j () = 0

structure SG (μ : Weights W) (x : W → Vec I) (n k : ℕ) (C : ℝ) : Prop where
  power : 0 < n
  one : 1 ≤ C
  support : Occupies x n k
  length : ∀ w, ‖x w‖^2 ≤ C * √(n:ℝ)
  directions : ∀ (v : Vec I) (s : ℕ),
    μ.mean (fun w => ⟪x w,v⟫^(2*s)) ≤ (C*s*‖v‖^2 / √(n:ℝ))^s

lemma SG.covariance (h : SG μ x n k C) (v : Vec I) :
    μ.mean (fun w => ⟪v,x w⟫^2) ≤ (C/√(n:ℝ))*‖v‖^2 := by
  have hu := h.directions v 1
  simp only [mul_one,Nat.cast_one,pow_one,real_inner_comm v (x _)] at hu
  exact hu.trans_eq (by ring)

lemma SG.kernel (h : SG μ x n k C) (s : ℕ) :
    gramMoment μ x (2*s) ≤ (C^2*s)^s := by
  rw [gramMoment,Weights.avg_columns]
  apply μ.mean_le
  intro j
  apply (h.directions (x j) s).trans
  have hp : 0 < (n:ℝ) := by exact_mod_cast h.power
  have hc := zero_le_one.trans h.one
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (h.length j) (by positivity : 0 ≤ C*s)).trans_eq (by ring)

end Quad
end Subthree.Frob
