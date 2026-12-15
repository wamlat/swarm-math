import Subthree.ProjectionTests

/-! Convert the operator and trace bounds of a rectangular contraction into a linear test. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}


variable {H : ℝ} {F : Matrix I I ℝ} {G : Matrix J J ℝ}
namespace Middle
open Quad (kron kron_transpose)
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k m : ℕ}

variable [DecidableEq I] {u₀ : Axes I} {e : I → ℝ} {s₀ : Finset I}
  {φ : Matrix I I ℝ →ₗ[ℝ] ℝ}

structure Effect (F : Matrix I I ℝ) (T₀ : Matrix L I ℝ) (d M b : ℝ) : Prop where
  support : T₀*F = T₀
  op : Op T₀ (√(1/d)*b)
  trace : ‖T₀‖^2 ≤ M*b^2

lemma Tests.gram (ht : Tests F k η φ) (hp : ∀ P, IsProj P → 0 ≤ φ P)
    (hk : 0 < k) (ha : 0 ≤ η) (hf : IsProj F)
    {T₀ : Matrix L I ℝ} (hh : Effect F T₀ k M b) (hb : 0 ≤ b) :
    φ (T₀ᵀ*T₀) ≤ (1+M)*η*b^2 := by
  obtain ⟨u,e,hg,he⟩ := scaled_basis T₀ zero_le_one
  rw [one_smul] at hg
  have hs : F*T₀ᵀ = T₀ᵀ := by
    simpa only [Matrix.transpose_mul,hf.symm] using congrArg Matrix.transpose hh.support
  have hv : Op (u.mat e) (b^2/k) := by
    rw [hg,show b^2/k = (√(1/(k:ℝ))*b)^2 from by
      rw [mul_pow,Real.sq_sqrt (by positivity)]; ring,sq]
    exact Op.trans (Op.transpose hh.op (by positivity)) (by positivity) hh.op
  rw [← hg]
  apply ht.axes hp hk (sq_nonneg _) ha _ he
  · intro i
    exact (le_abs_self _).trans (u.entries (by positivity) hv i)
  · rw [← u.trace,hg,gram_columns]
    exact hh.trace
  rw [hg,← Matrix.mul_assoc,hs]


end Middle

end Localize

end Residual

end Subthree.Frob
