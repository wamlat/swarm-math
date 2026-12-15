import Subthree.AxisSubsets

/-! Small-projection tests extend to bounded positive tests on the same space. -/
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

lemma plane_support (hs : F*u₀.mat e = u₀.mat e) (he : ∀ i ∈ s₀, 0 < e i) :
    F*plane u₀ s₀ = plane u₀ s₀ := by
  let v i := (e i)⁻¹*indicator s₀ i
  have hh : plane u₀ s₀ = u₀.mat e * u₀.mat v := by
    rw [← u₀.mul]
    apply congrArg u₀.mat
    funext i
    by_cases hi : i ∈ s₀
    · dsimp [v]
      rw [← mul_assoc,mul_inv_cancel₀ (he i hi).ne',one_mul]
    simp [indicator,hi,v]
  rw [hh,← Matrix.mul_assoc,hs]

def Tests (F : Matrix I I ℝ) (k : ℕ) (η : ℝ) (φ : Matrix I I ℝ →ₗ[ℝ] ℝ) : Prop :=
  ∀ P, IsProj P → F*P = P → P.trace ≤ k → φ P ≤ η*k

lemma Tests.axes (ht : Tests F k η φ) (hp : ∀ P, IsProj P → 0 ≤ φ P)
    (hk : 0 < k) (hb : 0 ≤ b) (ha : 0 ≤ η)
    (hs : F*u₀.mat e = u₀.mat e) (he : ∀ i, 0 ≤ e i)
    (hd : ∀ i, e i ≤ b/k) (hu : ∑ i, e i ≤ M*b) :
    φ (u₀.mat e) ≤ (1+M)*η*b := by
  rw [axis_sum,map_sum]
  simp only [map_smul,smul_eq_mul]
  refine threshold_sum hk he (fun i => hp _ (plane_proj u₀ {i})) hb ha hd hu ?_
  intro s hf hc
  have hh := ht _ (plane_proj u₀ s) (plane_support hs hf)
    (by rw [plane_size]; exact_mod_cast hc)
  rwa [plane_sum,map_sum] at hh


end Middle

end Localize

end Residual

end Subthree.Frob
