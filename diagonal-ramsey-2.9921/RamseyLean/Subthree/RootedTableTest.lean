import Subthree.RootedTables

/-! Testing a finer table with arbitrary coefficients on a finite family of coarse rectangles. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable {P Q L : Level W} {t : Q.Label → P.Label} {a b c d M N ε : ℝ}

omit [DecidableEq A] [DecidableEq B] in
lemma sum_avg (ρ : Weights A) (f : B → A → A → ℝ) :
    (∑ b, ρ.avg (f b)) = ρ.avg fun i j => ∑ b, f b i j := by
  simp only [Weights.avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma cross_eq (ht : ∀ i w, t (Q.tag i w) = P.tag i w) (V : P.Label → P.Label → ℝ)
    (H : Q.Label → Q.Label → ℝ) :
    cross μ P V Q H = test μ Q (pull t V) H := by
  have hh (a b : P.Label) :
      rectangle μ (P.event a) (P.event b) Q H =
        (Q.law μ).avg fun i j => (if t i = a then 1 else 0) *
          (if t j = b then 1 else 0) * H i j := by
    rw [rectangle_visible _ _ _ (visible_event ht a) (visible_event ht b),Weights.avg_rows]
  simp only [cross,hh,← Weights.avg_scale,sum_avg]
  unfold test
  apply congrArg (Q.law μ).avg
  funext i j
  simp [pull,ite_mul,mul_ite]

lemma cross_self (μ : ∀ i, Weights (W i)) (P : Level W) (V H : P.Label → P.Label → ℝ) :
    cross μ P V P H = test μ P V H :=
  cross_eq (t := id) (P := P) (Q := P) (fun _ _ => rfl) V H

end Subthree.Frob.Tensor.Rooted
