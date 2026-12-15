import Subthree.RootedTableMoments

/-! The increase in squared norm equals the mean square displacement under refinement. -/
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
variable {H F G : Table W}

def square (μ : ∀ i, Weights (W i)) (P : Level W) (V : P.Label → P.Label → ℝ) :=
  (P.law μ).avg fun a b => V a b ^ 2

def size (μ : ∀ i, Weights (W i)) (H : Table W) (P : Level W) := square μ P (H P)

lemma pull_square (ht : ∀ i w, t (Q.tag i w) = P.tag i w) (V : P.Label → P.Label → ℝ) :
    square μ Q (pull t V) = square μ P V := pull_avg ht (fun a b => V a b ^ 2)

lemma square_nn (μ : ∀ i, Weights (W i)) (P : Level W) (V : P.Label → P.Label → ℝ) :
    0 ≤ square μ P V := by
  rw [square,Weights.avg_rows]
  exact (P.law μ).mean_nonneg fun _ => (P.law μ).mean_nonneg fun _ => sq_nonneg _

lemma shift_square (μ : ∀ i, Weights (W i)) (P : Level W)
    (V L : P.Label → P.Label → ℝ) :
    square μ P (fun a b => L a b - V a b) =
      square μ P L + square μ P V - 2 * test μ P V L := by
  have he (x y : ℝ) : (x-y)^2 = x^2 + y^2 - 2 * (y*x) := by ring
  simp only [square,test,Weights.avg_rows,he,Weights.mean_add,Weights.mean_sub,Weights.mean_scale]

theorem Consistent.gap (h : Consistent μ H) (ht : ∀ i w, t (Q.tag i w) = P.tag i w) :
    square μ Q (fun a b => H Q a b - H P (t a) (t b)) = size μ H Q - size μ H P := by
  change square μ Q (fun a b => H Q a b - pull t (H P) a b) = _
  rw [shift_square μ Q (pull t (H P)) (H Q),h.test ht,pull_square ht]
  simp only [size,square,Rooted.test,pow_two]
  ring

end Subthree.Frob.Tensor.Rooted
