import Subthree.GroupedDegrees

/-! Bound the total coefficient energy after summing all terms of the same degree. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

variable {r : V → ℕ} {T : ∀ v : V, W → Matrix J (Fin (r v) → K) ℝ}

lemma component_cost (μ : Weights W) (r : V → ℕ)
    (T : ∀ v, W → Matrix J (Fin (r v) → K) ℝ) (v : V) :
    ∑ n ∈ degrees r, μ.mean (fun i => ‖component r T v n i‖^2) =
      μ.mean (fun i => ‖T v i‖^2) := by
  rw [sum_eq_single_of_mem (r v) (mem_degrees r v)]
  · simp [component]
  · intro n _ hn
    simp [component,Ne.symm hn,Weights.mean_const]

lemma collect_cost (μ : Weights W) (r : V → ℕ)
    (T : ∀ v, W → Matrix J (Fin (r v) → K) ℝ) :
    ∑ n ∈ degrees r, μ.mean (fun i => ‖collect r T n i‖^2) ≤
      Fintype.card V * ∑ v, μ.mean (fun i => ‖T v i‖^2) := by
  apply (sum_le_sum (s := degrees r)
    (fun n _ => sum_energies univ μ (fun v i => component r T v n i))).trans_eq
  rw [← mul_sum,sum_comm,card_univ]
  exact congrArg ((Fintype.card V:ℝ) * ·) (sum_congr rfl fun v _ => component_cost μ r T v)

lemma collect_bound (h : ∀ v, μ.mean (fun i => ‖T v i‖^2) ≤ b) :
    ∑ n ∈ degrees r, μ.mean (fun i => ‖collect r T n i‖^2) ≤
      (Fintype.card V:ℝ)^2*b := by
  apply (collect_cost μ r T).trans
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun v _ => h v)

end Slots

end Subthree.Frob
