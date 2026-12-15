import Subthree.EntropyTwoBases

/-! Fix spectral coordinates for the second moment under each law. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

open Frob Tensor Residual
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] {z : V → Vec I} {C : ℝ}

open _root_.Matrix Quad
variable [DecidableEq I] {a b x y k : ℝ} {A P Q : Matrix I I ℝ}

structure MomentAxes (μ : Weights V) (z : V → Vec I) where
  q : Axes I
  d : I → ℝ
  repr : q.mat d = momentMatrix μ z
  nn : ∀ i, 0 ≤ d i

def moments (μ : Weights V) (z : V → Vec I) : MomentAxes μ z := Classical.choice <| by
  have hp : (momentMatrix μ z).PosSemidef := by
    rw [momentMatrix, ← analysis_right]
    exact Localize.gram_pos _
  obtain ⟨q,d,he⟩ := axes _ (positive_symm hp)
  have h := hp.conjTranspose_mul_mul_same q.Q
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← he,q.diag,
    Matrix.posSemidef_diagonal_iff] at h
  exact ⟨q,d,he,h⟩

namespace MomentAxes
variable (D : MomentAxes μ z)

lemma upper (hz : ∀ i, ‖z i‖ ≤ C) (i : I) : D.d i ≤ C^2 := by
  apply (single_le_sum (f := D.d) (fun j _ => D.nn j) (mem_univ i)).trans
  rw [← D.q.trace,D.repr,momentMatrix, ← analysis_right, ← inner_trace,
    real_inner_self_eq_norm_sq,analysis_norm]
  exact μ.mean_le fun v => pow_le_pow_left₀ (norm_nonneg _) (hz v) _

def rad (a : ℝ) := D.q.root (fun i => D.d i + a)

lemma rad_symm : (D.rad a)ᵀ = D.rad a := D.q.root_symm _

lemma rad_sq (ha : 0 ≤ a) :
    D.rad a * D.rad a = momentMatrix μ z + a • (1 : Matrix I I ℝ) := by
  rw [rad,D.q.root_mul _ (fun i => add_nonneg (D.nn i) ha),D.q.add,D.repr,
    ← D.q.one, ← D.q.smul]
  simp only [mul_one]

end MomentAxes

end Ent

end Subthree
