import Subthree.PivotRetainedSum

/-! Both column updates at the old shifts give the exact entry on every retained row. -/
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

def gain (j : Bool) (f : x.V → ℝ) (w : Subtype x.retained) :=
  bump x.K.n (Ent.action (x.columnLaw j) (x.entries j) f w / (x.columnLaw j).mean f)

lemma gain_red (w : Subtype x.retained) :
    (x.K.redF x.C).row x.K.n (revise x.a hf hz) w.val =
      (x.K.redF x.C).row x.K.n x.a w.val * x.gain true f w := by
  have hi : 0 < x.red.Δ w.val :=
    (x.witness.top.red_stat _).active x.witness.top.pos x.K.hn _ w.property.1
  exact updated_factor x.red hf hz hi (Nat.zero_lt_of_lt x.K.hn)

lemma gain_blue (w : Subtype x.retained) :
    (x.K.blueF x.C).row x.K.n (revise x.b hg hm) w.val =
      (x.K.blueF x.C).row x.K.n x.b w.val * x.gain false g w := by
  have hi : 0 < x.blue.Δ w.val :=
    (x.witness.top.blue_stat _).active x.witness.top.pos x.K.hn _ w.property.1
  exact updated_factor x.blue hg hm hi (Nat.zero_lt_of_lt x.K.hn)

lemma changed_entry (Y Z : Finset x.V) (w : Subtype x.retained) :
    x.K.entry x.C x.Y x.Z x.a x.b w.val *
      (survival Y Z w.val * (x.gain true f w * x.gain false g w)) =
    x.K.entry x.C Y Z (revise x.a hf hz) (revise x.b hg hm) w.val := by
  rw [Scale.entry,ite_eq_left (x.in_domains w),Scale.entry,
    x.gain_red hf hz,x.gain_blue hg hm,survival]
  split <;> ring

end State

end Subthree
