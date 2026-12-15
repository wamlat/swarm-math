import Subthree.WickSeparate

/-! Recover the two separate contractions, including the negative sign already present in the matrix block. -/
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
open Ent.Normal (pairVec)
variable {x : Vec I} {v b : Vec J} {T : Matrix I I ℝ} {S' : Vec (I × I)}

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma coefficient_entry (h : T = -Quad.flatten S') (b : Vec J) (z : Arguments I J p q) :
    coefficient p q b S' z () =
      (-1:ℝ)^q * ((∏ i, b (z.1 i) ()) * ∏ j, entry T (z.2 j)) := by
  have he (k : I × I) : S' k () = (-1) * entry T k := by
    rw [h,entry,Matrix.neg_apply,neg_one_mul,neg_neg]
    rfl
  change (∏ i, b (z.1 i) ()) * (∏ j, S' (z.2 j) ()) = _
  simp only [he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_left_comm]

lemma mixed_block_product (hp : Pᵀ = P) (hq : Qᵀ = Q) (hn : 0 < n)
    (h : T = -Quad.flatten S') (x : Vec I) (v b : Vec J) (p q : ℕ) :
    ⟪√(n^(p+q)) • mixedVector p q P Q n (pairVec x v),coefficient p q b S'⟫ =
      (-1:ℝ)^q * (linearWick Q (√n • v) b p * quadWick P (√(√n) • x) T q) := by
  rw [entries,Fintype.sum_prod_type,linearWick,quadWick,repeatSum,repeatSum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro w _
  rw [Matrix.smul_apply,smul_eq_mul,mixed_entry_scaled hp hq hn,coefficient_entry h]
  ring

end Chaos

end Subthree.Frob.Residual.Retain
