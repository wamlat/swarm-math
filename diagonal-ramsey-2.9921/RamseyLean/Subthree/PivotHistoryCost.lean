import Subthree.PivotChangeRow

/-! After a finite history, reducing either column support can only improve the comparison. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Frob.Residual Frob.Residual.Pivot
open Overlaps.Cert (Arm Seed Feature factor allowed)
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {V : Type} [Fintype V] [DecidableEq V] {s : Setting} {P : Plan s}
  {Y Z Y' Z' : Finset V} {r t : ℕ} {a b : Seed V} {C : Colour V} {K : Scale P}

namespace Scale

def historyPrice (P : Plan s) (r t : ℕ) := (P.a*r+P.c*t)/s.w

lemma Priced.reduce (h : K.Priced C Y Z a b) (hh : K.Maximal C Y Z a b)
    (hw : Walk C Y Z Y' Z' r t) {a' b' : Seed V}
    (h₁ : allowed Y' K.r a') (h₂ : allowed Z' K.b b')
    (ha : ∀ i, a.1.mass i = 0 → a'.1.mass i = 0)
    (hb : ∀ i, b.1.mass i = 0 → b'.1.mass i = 0) :
    K.total C Y' Z' a' b' ≤ K.total C Y Z a b * exp
      ((a'.1.penaltyLog K.r K.x - a.1.penaltyLog K.r K.x) +
       (b'.1.penaltyLog K.b K.y - b.1.penaltyLog K.b K.y) - historyPrice P r t) := by
  have he := K.loss_le a' b' (S := support a) (T := support b)
    (fun i hi => ha i (carried a i hi)) (fun i hi => hb i (carried b i hi))
  apply le_of_mul_le_mul_right _ (exp_pos (-K.pen a' b'))
  apply (h _ _ _ _ hw a' b' h₁ h₂).trans
  rw [obj,mul_assoc,← exp_add,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hh.pos.le
  rw [exp_le_exp,historyPrice,neg_div]
  unfold pen normCost
  linarith only [he]

end Scale

def revise (a : Seed V) {f : V → ℝ} (hf : ∀ y, 0 ≤ f y) (hz : 0 < a.1.mean f) : Seed V :=
  (updated hf hz,a.2)

omit [DecidableEq V] in
lemma revise_allowed {u : ℝ} (ha : allowed Y u a) {f : V → ℝ}
    (hf : ∀ y, 0 ≤ f y) (hz : 0 < a.1.mean f) : allowed Y u (revise a hf hz) :=
  fun hu => updated_carried hf hz (ha hu)

end Subthree
