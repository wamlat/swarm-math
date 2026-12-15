import Subthree.ChaosColored

/-! Convolution identity for Gaussian pairing sums, including degenerate and signed symmetric kernels. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Wick
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B D K I J S T : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype K]
  [Fintype I] [Fintype J] [Fintype S] [Fintype T] [DecidableEq A] [DecidableEq B]
  [DecidableEq D] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {c d : A → A → ℝ}
variable {C : I → A → A → ℝ}

lemma color_blocks (t : A → I) (h : ∀ i a b, C i a b = C i b a) :
    paired (colored C t) =
      ∏ i, paired (fun a b : Fiber t i => C i a.val b.val) := by
  have hs (a b : A) : colored C t a b = colored C t b a := by
    by_cases he : t a = t b
    · simp [colored,he,h (t b) a b]
    simp [colored,he,Ne.symm he]
  have hb : blocked t (colored C t) = colored C t := by
    funext a b
    by_cases hg : t a = t b <;> simp [blocked,colored,hg]
  have he := paired_blocks t hs
  rw [hb] at he
  apply he.trans
  apply prod_congr rfl
  intro i _
  apply congrArg paired
  funext a b
  simp only [colored,a.property,b.property,ite_true]

theorem convolution (h : ∀ i a b, C i a b = C i b a) :
    paired (fun a b => ∑ i, C i a b) =
      ∑ t : A → I, ∏ i, paired (fun a b : Fiber t i => C i a.val b.val) := by
  simp_rw [← color_blocks _ h]
  unfold paired
  rw [sum_comm (s := univ) (t := univ) (f := fun t m => weight (colored C t) m)]
  exact sum_congr rfl fun m _ => (color_weight C m).symm


end Chaos

end Subthree.Frob.Residual.Retain
