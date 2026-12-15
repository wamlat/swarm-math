import Subthree.ChaosCovarianceOperator

/-! Label one slot for each vector coefficient and two slots for every matrix coefficient. -/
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
variable {p q : ℕ} {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {n : ℝ}

abbrev Indices (p q : ℕ) := Fin p ⊕ Bool × Fin q
abbrev Arguments (I J : Type) (p q : ℕ) := Shape J (I × I) p q

def coordinates (v : Arguments I J p q) : Indices p q → I ⊕ J
  | .inl i => .inr (v.1 i)
  | .inr (true,i) => .inl (v.2 i).1
  | .inr (false,i) => .inl (v.2 i).2

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma coordinates_inj :
    Function.Injective (coordinates (I := I) (J := J) (p := p) (q := q)) := by
  intro v u h
  apply Prod.ext
  · funext i
    exact Sum.inr.inj (congrFun h (.inl i))
  funext i
  exact Prod.ext (Sum.inl.inj (congrFun h (.inr (true,i))))
    (Sum.inl.inj (congrFun h (.inr (false,i))))

def slotScale (n : ℝ) : Indices p q → ℝ
  | .inl _ => n
  | .inr _ => √n

lemma scale_product (hn : 0 ≤ n) (p q : ℕ) :
    (∏ a : Indices p q, slotScale n a) = n^(p+q) := by
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_bool]
  simp only [slotScale,prod_const,card_univ,Fintype.card_fin,← mul_pow,Real.mul_self_sqrt hn,
    pow_add]


end Chaos

end Subthree.Frob.Residual.Retain
