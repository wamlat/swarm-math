import Subthree.CheckedSide

/-! Any integer between the endpoints is a permitted split. On
the constant-variance segment the Gaussian coordinate decreases
as the other coordinate increases. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

namespace Vertex

namespace Curve

namespace Box

def permit (B : Box) (mass : Bool) (u : ℕ) :=
  if mass then decide (B.b ≤ u ∧ u ≤ B.b' ∧ (B.fixed = true → u ≤ B.a+B.b))
  else decide (B.c ≤ u ∧ u ≤ B.d)

def gaussian (B : Box) (u : ℕ) := if B.fixed then B.a+B.b-u else B.a

def child (B : Box) (mass : Bool) (u : ℕ) (hi : Bool) : Box :=
  if mass then
    if hi then { B with a := B.gaussian u, b := u }
    else { B with a' := B.gaussian u, b' := u }
  else
    if hi then { B with c := u } else { B with d := u }

variable {B : Box} {X : Cell} {u : ℕ} {t : ℝ}

lemma mass_pos (h : B.Matches X) (ht : blend t X.b X.b' = val u)
    (hu : B.fixed = true → u ≤ B.a+B.b) : blend t X.a X.a' = val (B.gaussian u) := by
  have hh := X.law
  rw [h.fixed] at hh
  rw [gaussian]
  split_ifs at hh ⊢ with hf
  · rw [show val (B.a+B.b-u) = val B.a + val B.b - val u by
      rw [← val_add,val,Nat.cast_sub (hu hf),sub_div]; rfl]
    rw [← h.leftA,← h.leftB,← ht]
    unfold blend
    linear_combination -t * hh
  rw [hh,blend_const,← h.leftA,hh]

theorem Matches.split (h : B.Matches X) {mass : Bool} (hu : B.permit mass u = true) :
    ∃ a : Cut, ∀ i, (B.child mass u i).Matches (a.child X i) := by
  cases mass
  · change decide (B.c ≤ u ∧ u ≤ B.d) = true at hu
    obtain ⟨hl,hr⟩ := of_decide_eq_true hu
    obtain ⟨t,ht,he⟩ := blend_exists (show val u ∈ Icc X.scale.c X.scale.d by
      rw [h.left,h.right]; exact ⟨val_mono hl,val_mono hr⟩)
    refine ⟨⟨false,t,ht⟩,?_⟩
    rw [h.left,h.right] at he
    rintro (_|_) <;> constructor <;>
      simp [Cut.child,Cut.part,child,Cell.inScale,blend_start,blend_finish,← he,
        h.leftA,h.leftB,h.rightA,h.rightB,h.left,h.right,h.fixed]
  change decide (B.b ≤ u ∧ u ≤ B.b' ∧ (B.fixed = true → u ≤ B.a+B.b)) = true at hu
  obtain ⟨hl,hr,hb⟩ := of_decide_eq_true hu
  obtain ⟨t,ht,he⟩ := blend_exists (show val u ∈ Icc X.b X.b' by
    rw [h.leftB,h.rightB]; exact ⟨val_mono hl,val_mono hr⟩)
  have ha := mass_pos h he.symm hb
  rw [h.leftA,h.rightA] at ha
  rw [h.leftB,h.rightB] at he
  refine ⟨⟨true,t,ht⟩,?_⟩
  rintro (_|_) <;> constructor <;>
    simp [Cut.child,Cut.part,child,Cell.inMass,blend_start,blend_finish,← he,ha,
      h.leftA,h.leftB,h.rightA,h.rightB,h.left,h.right,h.fixed]

end Box

end Curve

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
