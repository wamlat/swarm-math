import Subthree.RootedProjectedNorm

/-! The moments and primitive components give bounded consistent tables. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable (X Y : Side μ I A) (e : B ⊕ C ≃ A) (T S : Event W) (P : Level W)

lemma Side.value_bound :
    ‖self (P.law μ) (X.value P)‖^2 ≤ ‖image (covariance X.full)‖^2 :=
  energy_bound X.full P

lemma Side.core_bound :
    ‖self (P.law μ) (X.core P)‖^2 ≤ ‖image (covariance X.full)‖^2 :=
  (self_projected (P.law μ) (X.value P)).trans (X.value_bound P)

theorem moment_regular : RegularTable μ (momentCell X Y) := by
  refine ⟨moment_consistent X Y,‖image (covariance X.full)‖^2 + ‖image (covariance Y.full)‖^2,?_⟩
  rintro _ ⟨Q,rfl⟩
  exact (paired_bound (μ := μ) Q (X.value Q) (Y.value Q)).trans
    (add_le_add (X.value_bound Q) (Y.value_bound Q))

theorem cumulant_regular : RegularTable μ (cumulantCell X Y) := by
  refine ⟨cumulant_consistent X Y,‖image (covariance X.full)‖^2 + ‖image (covariance Y.full)‖^2,?_⟩
  rintro _ ⟨Q,rfl⟩
  exact (paired_bound (μ := μ) Q (X.core Q) (Y.core Q)).trans
    (add_le_add (X.core_bound Q) (Y.core_bound Q))

end Subthree.Frob.Tensor.Rooted
