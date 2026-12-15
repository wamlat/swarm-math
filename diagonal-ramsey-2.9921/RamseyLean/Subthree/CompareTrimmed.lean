import Subthree.PrepareTruncation

/-! Transfer a uniform estimate on trimmed tensors back to the original tensor with an explicit loss. -/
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

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)

open Slots
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty I]
  {S T B C₀ D E : Finset A} {z y : Vec (A → I)}
  {d q t ε δ : ℝ}

variable {m x : Vec (A → I)} {H₀ ξ τ : ℝ}

variable {R₀ : Finset (Finset A)} {j : ℕ}

lemma compare_trimmed (hn : 0 < n) (hh : 0 < H₀)
    (h : Ready (n • z) m n H₀ a δ ε) (he : ε ≤ δ)
    (ht : ∀ y : Vec (A → I), Form y n (cap a (steps A)) (cap a (steps A)*scale (steps A) ε) →
      |⟪y,m⟫| ≤ δ*n) :
    |⟪z,m⟫| ≤ scale (steps A) (δ+δ)*H₀ + δ := by
  obtain ⟨y,hy,hc⟩ := h.form
  have hr : |⟪n • z,m⟫| ≤ scale (steps A) (δ+ε)*(H₀*n) + δ*n := by
    have hu : ⟪n • z,m⟫ = ⟪n • z-y,m⟫ + ⟪y,m⟫ := by
      rw [inner_sub_left,sub_add_cancel]
    rw [hu]
    exact (abs_add_le _ _).trans (add_le_add hc (ht y hy))
  rw [real_inner_smul_left,abs_mul,abs_of_pos hn,mul_comm n] at hr
  apply le_of_mul_le_mul_right _ hn
  apply hr.trans
  rw [add_mul,mul_assoc]
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right he _) (by positivity)) (mul_pos hh hn).le

end Trim

end Residual

end Subthree.Frob
