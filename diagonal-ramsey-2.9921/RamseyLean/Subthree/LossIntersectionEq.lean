import Subthree.RunUnionError

/-! The value of a scaled intersection does not depend on which equality decision is used for the column type. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {f g : W → I → ℝ} {L : W → V → ℝ}
  {a : I → Finset V} {n k m r : ℕ} {C D B b δ η d H : ℝ}
  {G : I → I → Prop} {u : V → I → ℝ} {w : W × W}
variable [DecidableEq V] {U : Finset I} {t : ℝ}

omit [Fintype I] in
lemma shared_eq (ν : Weights V) (a : I → Finset V) (n : ℕ) (l q : I) :
    ES.mass ν (a l ∩ a q) * n = sharedMass ν a n l q := by
  rw [mul_comm,sharedMass]
  congr 2
  ext
  simp only [mem_inter]

end Subthree.Labels
