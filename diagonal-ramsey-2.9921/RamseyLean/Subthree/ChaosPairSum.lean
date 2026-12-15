import Subthree.RunHigherTest

/-! A scalar matching sum for an arbitrary symmetric array of pair weights. -/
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

def weight (c : A → A → ℝ) (m : Matching A) :=
  ∏ i, c (enumeration m (true,i)) (enumeration m (false,i))

def paired (c : A → A → ℝ) :=
  ∑ m : Matching A, weight c m

def oriented (q : A → ℕ) (c : A → A → ℝ) (m : Matching A) (a : A) :=
  if q a < q (m.val a) then c a (m.val a) else 1

omit [DecidableEq A] in
lemma oriented_product (q : A → ℕ) (hq : Function.Injective q)
    (hc : ∀ i j, c i j = c j i) (m : Matching A) :
    ∏ a, oriented q c m a = weight c m := by
  rw [← (enumeration m).prod_comp,Fintype.prod_prod_type,Fintype.prod_bool,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have hu := side_ne hq (partner_ne m) (enumeration m (true,i))
  simp only [oriented,← enumeration_mate m,partner,Bool.not_true,Bool.not_false] at hu ⊢
  rcases hu with h|h
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h.le),mul_one]
  rw [ite_eq_right (not_lt.mpr h.le),ite_eq_left h,one_mul,hc]


end Chaos

end Subthree.Frob.Residual.Retain
