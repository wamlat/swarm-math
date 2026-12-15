import Subthree.RetentionCap

/-! The normalized transpose is a permitted test, giving the needed bound on the Gram matrix in one step. -/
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

def fourth (S : Finset A) (z : Vec (A → I)) := ‖(cut S z)ᵀ * cut S z‖

lemma Small.fourth (hz : Small S z r ε) (ha : 0 < a) (ho : Op (cut S z) a)
    (hs : ‖z‖ ≤ a*r) : fourth S z ≤ a*ε := by
  let F := (cut S z)ᵀ
  have hv : Op (a⁻¹ • F) 1 := by
    intro _ _ X
    have ht := Op.smul (Op.transpose ho ha.le) a⁻¹ X
    rwa [abs_of_pos (inv_pos.mpr ha),inv_mul_cancel₀ ha.ne'] at ht
  have hh : ‖a⁻¹ • F‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha]
    simpa only [F,Matrix.frobenius_norm_transpose,cut_size] using hs
  have he := hz _ hv hh
  rw [Matrix.smul_mul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
    inv_mul_le_iff₀ ha] at he
  exact he

lemma Deletion.rank (h : Deletion S z y a) (ha : 0 < a) (hs : ‖z‖ ≤ a*r) :
    ∃ P : Matrix (Key S I) (Key S I) ℝ,
      IsProj P ∧ ‖P‖ ≤ r ∧ cut S (z-y) = P*cut S z := by
  obtain ⟨P,hp,hh,he⟩ := h.removed
  refine ⟨P,hp,?_,he⟩
  apply le_of_mul_le_mul_left _ ha
  rw [← mul_pow] at hh
  exact (le_of_sq_le_sq hh (norm_nonneg _)).trans hs

lemma Deletion.cost (h : Deletion S z y a) (ha : 0 < a) (hs : ‖z‖ ≤ a*r)
    (hz : Small S z r ε) : ‖z-y‖ ≤ ε := by
  obtain ⟨P,hp,hh,he⟩ := h.rank ha hs
  rw [← cut_size S,he]
  exact hz P hp.bound hh

end Trim

end Residual

end Subthree.Frob
