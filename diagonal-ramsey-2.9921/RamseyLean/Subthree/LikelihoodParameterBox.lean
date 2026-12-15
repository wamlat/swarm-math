import Subthree.LikelihoodPolyTruncation

/-! One compact parameter box suffices in all dimensions. Each polynomial representation has a common coefficient bound there. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}

def radius (L : ℝ) : Option ℕ → ℝ
  | none => L^2
  | some k => L^(k+2)

def boxSet (L : ℝ) : Set Parameters :=
  {z | ∀ k, z k ∈ Set.Icc (-(radius L k)) (radius L k)}

lemma compact_box (L : ℝ) : IsCompact (boxSet L) :=
  isCompact_pi_infinite (s := fun k => Set.Icc (-(radius L k)) (radius L k)) fun _ =>
    isCompact_Icc

lemma box_bound (L : ℝ) {c : A → Parameters → ℝ} (hc : ∀ i, Continuous (c i)) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ i z, z ∈ boxSet L → |c i z| ≤ b := by
  choose C hC using fun i => (compact_box L).exists_bound_of_continuousOn
    (hc i).continuousOn
  obtain ⟨b,hb⟩ := Finite.bddAbove_range C
  refine ⟨max b 0,le_max_right _ _,?_⟩
  intro i z hz
  rw [← Real.norm_eq_abs]
  exact (hC i z hz).trans ((hb (Set.mem_range_self i)).trans (le_max_left _ _))

end Chaos

end Subthree.Frob.Residual.Retain
