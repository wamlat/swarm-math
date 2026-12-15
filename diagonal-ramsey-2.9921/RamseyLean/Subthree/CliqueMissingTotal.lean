import Subthree.CliqueMass

/-! Double-count the missing blue edges from rows of small red degree to the largest blue clique. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace ES
variable {V : Type} [Fintype V] [DecidableEq V]
  {C : Colour V} {W Q S Y Z : Finset V} {μ : Weights V}
  {N k : ℕ} {j : Bool} {p a b c d t δ ε : ℝ}

lemma missing_total (C : Colour V) (μ : Weights V) (Q : Finset V) :
    ∑ x, μ.mass x * ((misses C Q x).card:ℝ) = ∑ v ∈ Q, (degree C true μ v + μ.mass v) := by
  simp only [← missing_mass,Weights.mean]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum,sum_boole]
  rfl

lemma Largest.missing_bound (h : Largest C W Q) (hb : C.Bad W N N) (hd : 0 ≤ d)
    (hμ : ∀ x, μ.mass x ≤ d) (hw : ∀ x ∈ W, degree C true μ x ≤ d) :
    ∑ x ∈ W, μ.mass x * ((misses C Q x).card:ℝ) ≤ N * (2*d) := by
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ W)
    (fun x _ _ => mul_nonneg (μ.nonneg x) (Nat.cast_nonneg _))).trans
  rw [missing_total]
  apply (sum_le_sum (s := Q) (g := fun _ => 2*d)
    (fun v hv => by linarith only [hμ v,hw v (h.sub hv)])).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb.2 Q h.sub h.mono).le) (by positivity)


end ES

end Subthree
