import Subthree.ChaosPairBlocks

/-! Give each matched pair one color. A sum of covariance kernels expands independently over these colors. -/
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

def colored (C : I → A → A → ℝ) (t : A → I) (a b : A) :=
  if t a = t b then C (t a) a b else 0

lemma color_sum (f : I → ℝ) :
    ∑ r : Bool → I, (if r true = r false then f (r true) else 0) = ∑ i, f i := by
  rw [← (Equiv.boolArrowEquivProd I).symm.sum_comp,Fintype.sum_prod_type]
  simp [Equiv.boolArrowEquivProd_symm_apply]

lemma color_weight (C : I → A → A → ℝ) (m : Matching A) :
    ∑ t : A → I, weight (colored C t) m =
      weight (fun a b => ∑ i, C i a b) m := by
  let e := enumeration m
  let f (k : Idx A) (t : Bool → I) :=
    if t true = t false then C (t true) (e (true,k)) (e (false,k)) else 0
  calc
    _ = ∑ r : Idx A → Bool → I, ∏ k, f k (r k) :=
      ((Tensor.unpack e I).sum_comp (fun r => ∏ k, f k (r k)))
    _ = ∏ k, ∑ t, f k t := (Fintype.prod_sum f).symm
    _ = _ := prod_congr rfl fun k _ => color_sum (fun i => C i (e (true,k)) (e (false,k)))


end Chaos

end Subthree.Frob.Residual.Retain
