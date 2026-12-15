import Subthree.SandwichBounds

/-! Inserting a multiplier between generators gives a sequence
bounded in the row norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Generator
variable (S : Generator I J n) (T : Generator K L n) (D : Multiplier J L)

def inserted (i : ℕ) := S.T i * D.T i * (T.T i)ᵀ

lemma inserted_bound :
    ∀ᶠ i in U, ‖S.inserted T D i‖ ≤ D.C * √(S.C*T.C) := by
  filter_upwards [S.fourth,T.fourth,D.bound] with i hs ht hd
  exact (sandwich_norm _ _ D.nn hd).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul hs ht (norm_nonneg _) S.nn)) D.nn)

def middle : Seq (Mats I K) := Ultra.Seq.mk _ (Controlled.of_bound (S.inserted_bound T D))

lemma middle_bound : ‖image (S.middle T D)‖ ≤ D.C * √(S.C*T.C) :=
  le_of_tendsto (image_norm _) (S.inserted_bound T D)

lemma middle_difference (E : Multiplier J L) (Y : ∀ i, Mats J L i)
    {ε : ℝ} (he : 0 ≤ ε) (h : ∀ᶠ i in U, Op (D.T i-Y i) ε ∧
      ‖Y i - E.T i‖ ≤ ε*(n i:ℝ)) :
    ∀ᶠ i in U, nuclear ((S.middle T D).val i - (S.middle T E).val i) ≤
      ε * (S.C*T.C + √(S.C*T.C)) * (n i:ℝ) := by
  have hs := S.nn
  have ht := T.nn
  filter_upwards [S.fourth,T.fourth,S.second,T.second,h] with i ha hb hx hy hi
  let A := S.T i
  let B := T.T i
  have heq : (S.middle T D).val i - (S.middle T E).val i =
      A*(D.T i-Y i)*Bᵀ + A*(Y i-E.T i)*Bᵀ := by
    change A*D.T i*Bᵀ - A*E.T i*Bᵀ = _
    rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul]; abel
  rw [heq]
  apply (nuclear_add _ _).trans
  apply (add_le_add ((sandwich_op_cost A B hi.1 he).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hx hy (norm_nonneg _) (by positivity)) he))
    ((sandwich_cost A B _).trans
    (mul_le_mul hi.2 (Real.sqrt_le_sqrt (mul_le_mul ha hb (norm_nonneg _) hs))
      (Real.sqrt_nonneg _) (by positivity)))).trans_eq
  rw [mul_mul_mul_comm S.C _ T.C,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  ring

end Generator
end Subthree.Frob
