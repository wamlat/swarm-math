import Subthree.TraceDecrement

/-! A trace bound gives a dimension-free number of dominated rank-one summands for every positive accuracy. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

open Ent.Normal
variable [DecidableEq I] {P Q : Matrix I I ℝ} {v : Vec I} {c d : ℝ} {k m : ℕ}

theorem trace_approximation (hp : P.PosSemidef) (ht : 0 < t) (hc : P.trace ≤ k*t) :
    ∃ q : Fin k → Vec I, (∀ j, (P-dyad (q j)).PosSemidef) ∧
      ‖P - ∑ j, dyad (q j)‖^2 ≤ t * P.trace := by
  induction k generalizing P with
  | zero =>
    apply zero_approximation hp
    simp only [Nat.cast_zero,zero_mul] at hc
    have hz := le_antisymm ((norm_trace hp).trans hc) (norm_nonneg _)
    rw [hz,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg ht.le hp.trace_nonneg
  | succ k ih =>
    rcases decrement hp t with h|⟨v,hv,hvt⟩
    · exact zero_approximation hp h _
    have hd : (P-dyad v).trace ≤ k*t := by
      rw [Matrix.trace_sub]
      push_cast at hc
      linarith only [hc,hvt]
    obtain ⟨q,hq,he⟩ := ih hv hd
    let u : Fin (k+1) → Vec I := Fin.cons v q
    refine ⟨u,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa only [u,Fin.cons_zero] using hv
      | succ j =>
        have hg := (hq j).add (dyad_pos v)
        rw [show P - dyad v - dyad (q j) + dyad v = P - dyad (q j) by abel] at hg
        simpa only [u,Fin.cons_succ] using hg
    rw [Fin.sum_univ_succ,← sub_sub]
    simp only [u,Fin.cons_zero,Fin.cons_succ]
    refine he.trans (mul_le_mul_of_nonneg_left ?_ ht.le)
    rw [Matrix.trace_sub]
    exact sub_le_self _ (dyad_pos v).trace_nonneg

end Quad
end Subthree.Frob
