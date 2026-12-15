import Subthree.TrimmedForm

/-! Select one test for each finite row, using a zero test if every test is already sufficiently small. -/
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

lemma detection (z : Vec (A → I)) (S : Finset A) (hr : 0 ≤ r) (ε : ℝ) :
    ∃ (J : Type) (_ : Fintype J) (X : Matrix J (Key S I) ℝ),
      Op X 1 ∧ ‖X‖ ≤ r ∧ (¬Small S z r ε → ε < ‖X*cut S z‖) := by
  by_cases h : Small S z r ε
  · refine ⟨Unit,inferInstance,0,?_,by rwa [norm_zero],fun he => (he h).elim⟩
    intro _ _ X
    rw [Matrix.zero_mul,norm_zero,one_mul]
    exact norm_nonneg _
  unfold Small at h
  push Not at h
  obtain ⟨J,inst,X,hx,hh,he⟩ := h
  exact ⟨J,inst,X,hx,hh,fun _ => he⟩

end Trim

end Residual

end Subthree.Frob
