import Subthree.WickInsert

/-! Linearity of contraction against a tensor power, with its empty product convention. -/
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
variable {k : K → ℝ} {f g : (Fin n → K) → ℝ}

omit [DecidableEq K] in
lemma repeat_add (k : K → ℝ) (f g : (Fin n → K) → ℝ) :
    repeatSum n k (fun u => f u + g u) = repeatSum n k f + repeatSum n k g := by
  simp only [repeatSum,mul_add,sum_add_distrib]

omit [DecidableEq K] in
lemma repeat_sub (k : K → ℝ) (f g : (Fin n → K) → ℝ) :
    repeatSum n k (fun u => f u - g u) = repeatSum n k f - repeatSum n k g := by
  simp only [repeatSum,mul_sub,sum_sub_distrib]

omit [DecidableEq K] in
lemma repeat_scale (k : K → ℝ) (s : ℝ) (f : (Fin n → K) → ℝ) :
    repeatSum n k (fun u => s * f u) = s * repeatSum n k f := by
  simp only [repeatSum,mul_sum,mul_left_comm s]

omit [DecidableEq K] [DecidableEq A] in
lemma repeat_sum (k : K → ℝ) (F : A → (Fin n → K) → ℝ) :
    repeatSum n k (fun u => ∑ a, F a u) = ∑ a, repeatSum n k (F a) := by
  simp only [repeatSum,mul_sum]
  rw [sum_comm]

omit [DecidableEq K] in
lemma repeat_empty (k : K → ℝ) (f : (Fin 0 → K) → ℝ) : repeatSum 0 k f = f default := by
  simp [repeatSum]

omit [DecidableEq K] in
lemma repeat_congr (he : ∀ u, f u = g u) : repeatSum n k f = repeatSum n k g :=
  congrArg (repeatSum n k) (funext he)

end Chaos

end Subthree.Frob.Residual.Retain
