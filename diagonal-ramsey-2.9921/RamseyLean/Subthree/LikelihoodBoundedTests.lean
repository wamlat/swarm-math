import Subthree.LikelihoodClipping

/-! The clipped moments, entropy and capped squared error are bounded continuous tests at fixed cutoffs. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {M D z : ℝ} {φ : ℝ → ℝ}

def BoundedTest (φ : ℝ → ℝ) := Continuous φ ∧ ∃ C : ℝ, ∀ z, |φ z| ≤ C

lemma BoundedTest.clamp (hc : Continuous φ) (hM : 0 ≤ M) :
    BoundedTest (fun z => φ (clipped M z)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := M)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hc.comp (show Continuous (clipped M) by unfold clipped; fun_prop),C,?_⟩
  intro z
  rw [← Real.norm_eq_abs]
  exact hC _ (clipped_mem hM z)

lemma BoundedTest.energy (hM : 0 ≤ M) (p : ℕ) :
    BoundedTest (fun z => (clipped M z)^(2*p)) :=
  BoundedTest.clamp (φ := fun z => z^(2*p)) (by fun_prop) hM

lemma BoundedTest.entropy (hM : 0 ≤ M) :
    BoundedTest (fun z => Ent.xlog (clipped M z)) :=
  BoundedTest.clamp Real.continuous_mul_log hM

lemma BoundedTest.error (M : ℝ) (hD : 0 ≤ D) :
    BoundedTest (cappedError M D) := by
  refine ⟨by unfold cappedError clipped; fun_prop,D,?_⟩
  intro z
  rw [cappedError,abs_of_nonneg (le_min (sq_nonneg _) hD)]
  exact min_le_right _ _

end Chaos

end Subthree.Frob.Residual.Retain
