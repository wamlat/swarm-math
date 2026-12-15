import Subthree.RootedMarginals

/-! Tables indexed by finite observations and tests pulled back from a coarser observation. -/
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

abbrev Table (W : ℕ → Type) := ∀ P : Level W, P.Label → P.Label → ℝ

def test (μ : ∀ i, Weights (W i)) (P : Level W) (V H : P.Label → P.Label → ℝ) :=
  (P.law μ).avg fun a b => V a b * H a b

def pull (t : B → A) (V : A → A → ℝ) (a b : B) :=
  V (t a) (t b)

def cross (μ : ∀ i, Weights (W i)) (P : Level W) (V : P.Label → P.Label → ℝ)
    (Q : Level W) (H : Q.Label → Q.Label → ℝ) :=
  ∑ a, ∑ b, V a b * rectangle μ (P.event a) (P.event b) Q H

omit [∀ i, Fintype (W i)] in
lemma visible_event (ht : ∀ i w, t (Q.tag i w) = P.tag i w) (a : P.Label) :
    visible (P.event a) Q (fun b => if t b = a then 1 else 0) := by
  intro i w
  simp [ht,mark,Level.event]
  rfl

lemma pull_avg (ht : ∀ i w, t (Q.tag i w) = P.tag i w) (V : P.Label → P.Label → ℝ) :
    (Q.law μ).avg (pull t V) = (P.law μ).avg V := by
  rw [Weights.avg_rows,Weights.avg_rows]
  refine Eq.trans ?_ (Level.lift_mean μ ht (fun a => (P.law μ).mean (V a)))
  apply congrArg (Q.law μ).mean
  exact funext fun b => Level.lift_mean μ ht (V (t b))

end Subthree.Frob.Tensor.Rooted
