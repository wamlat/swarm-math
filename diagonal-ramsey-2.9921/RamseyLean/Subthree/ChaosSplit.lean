import Subthree.ChaosDisjoint

/-! Two useful specializations of the matching convolution. -/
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

theorem paired_disjoint {u : B → B → ℝ}
    (hc : ∀ i j, c i j = c j i) (hu : ∀ i j, u i j = u j i) :
    paired (disjoint c u) = paired c * paired u := by
  have hs := disjoint_symm hc hu
  have he : blocked side (disjoint c u) = disjoint c u := by
    funext i j
    cases i <;> cases j <;> rfl
  rw [← he,paired_blocks _ hs,Fintype.prod_bool]
  congr 1
  · exact (paired_congr (leftFiber A B) (fun i j => hs i.val j.val) (fun _ _ => rfl)).symm
  exact (paired_congr (rightFiber A B) (fun i j => hs i.val j.val) (fun _ _ => rfl)).symm

abbrev restricted (c : A → A → ℝ) (t : A → Bool) (v : Bool) :=
  fun a b : Fiber t v => c a.val b.val

theorem paired_add (hc : ∀ i j, c i j = c j i) (hd : ∀ i j, d i j = d j i) :
    paired (fun a b => c a b + d a b) =
      ∑ t : A → Bool, paired (restricted c t true) * paired (restricted d t false) := by
  have hu (v : Bool) (a b : A) : (if v then c else d) a b = (if v then c else d) b a := by
    cases v
    · exact hd a b
    exact hc a b
  simpa only [Fintype.sum_bool,Fintype.prod_bool,Bool.false_eq_true,ite_false,ite_true] using
    convolution (C := fun v : Bool => if v then c else d) hu


end Chaos

end Subthree.Frob.Residual.Retain
