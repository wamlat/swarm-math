import Subthree.PivotChangedEntry

/-! The continuation inequality pays for the new multipliers on every surviving retained row. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Frob.Residual Frob.Residual.Pivot
open Overlaps.Cert (Arm Seed Feature factor allowed)
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {V : Type} [Fintype V] [DecidableEq V] {s : Setting} {P : Plan s}
  {Y Z Y' Z' : Finset V} {r t : ℕ} {a b : Seed V} {C : Colour V} {K : Scale P}

namespace State
variable (x : State P) {f g : x.V → ℝ}
  (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y)
  (hz : 0 < x.a.1.mean f) (hm : 0 < x.b.1.mean g)

lemma history_budget {Y Z : Finset x.V} {r t : ℕ}
    (h : Walk x.C x.Y x.Z Y Z r t)
    (h₁ : allowed Y x.K.r (revise x.a hf hz))
    (h₂ : allowed Z x.K.b (revise x.b hg hm)) :
    x.witness.top.μ.kept x.retained * x.law.mean
      (fun w => survival Y Z w.val * (x.gain true f w * x.gain false g w)) ≤
      exp (logCost x.a.1 x.K.r x.K.x f + logCost x.b.1 x.K.b x.K.y g -
        Scale.historyPrice P r t) := by
  have hu := x.witness.continuation.reduce x.witness.top h h₁ h₂
    (updated_null hf hz) (updated_null hg hm)
  have hl := x.retained_sum _ _ (x.K.entry_nn x.C Y Z (revise x.a hf hz) (revise x.b hg hm))
    (fun w => (x.changed_entry hf hg hz hm Y Z w).le)
  apply le_of_mul_le_mul_right _ x.witness.top.pos
  rw [mul_comm (exp _),← updated_cost hf hz,← updated_cost hg hm]
  exact hl.trans hu

end State

end Subthree
