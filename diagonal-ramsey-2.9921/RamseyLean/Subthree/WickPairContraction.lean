import Subthree.WickPairEndpoints

/-! Contract a matrix endpoint against the covariance projection. Both choices give the same row of the matrix. -/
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
variable {p q n : ℕ} {P : Matrix K K ℝ} {X b : Vec K} {T : Matrix K K ℝ}

def entry (T : Matrix K K ℝ) (z : K × K) := T z.1 z.2

omit [DecidableEq K] in
lemma entry_contract (hp : P*T = T) (i : K) (f : K → ℝ) :
    (∑ z : K × K, entry T z * (-P i z.1 * f z.2)) =
      -∑ j, T i j * f j := by
  rw [Fintype.sum_prod_type,sum_comm,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  have he := congrFun (congrFun hp i) j
  rw [Matrix.mul_apply] at he
  rw [← he,sum_mul,← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  unfold entry
  ring

omit [DecidableEq K] in
lemma endpoint_contract (hp : P*T = T) (ht : Tᵀ = T) (s : Bool) (i : K) (f : K → ℝ) :
    (∑ z : K × K, entry T z * (-P i (endpoint z s) * f (endpoint z (!s)))) =
      -∑ j, T i j * f j := by
  cases s
  · rw [← (Equiv.prodComm K K).sum_comp,← entry_contract hp]
    apply sum_congr rfl
    rintro ⟨j,k⟩ _
    have he : T k j = T j k := congrFun (congrFun ht j) k
    simp [entry,he,endpoint]
  exact entry_contract hp i f

end Chaos

end Subthree.Frob.Residual.Retain
