import Subthree.PivotTypicalBound

/-! An entropy upper bound for a single row gives the logarithmic charge bound for every fixed product. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}

variable {b : ℝ}

def Factor.Affords (a : R.Factor j) (b : ℝ) :=
  Typical R.rowWeights (fun v => AtMost (fun i => a.entropy i (v i)) b)

lemma Factor.of_entropy {a : R.Factor j}
    (h : Tendsto (fun i => (R.rowWeights i).mean fun v => max (a.entropy i v - b) 0) U (𝓝 0)) :
    a.Affords b := by
  refine (Typical.of_mean (f := fun i v => max (a.entropy i v - b) 0)
    (fun _ _ => le_max_right _ _) h).mono ?_
  intro v hv
  have hh := hv.add_const b
  rw [zero_add] at hh
  refine ⟨_,hh,.of_forall fun i => ?_⟩
  exact sub_le_iff_le_add.mp (le_max_left _ _)

lemma constant_affords (R : Run P) (j : Bool) : (R.constantFactor j).Affords 0 := by
  apply Typical.pure
  intro v
  apply AtMost.of_tendsto
  simp [Factor.entropy,R.constant_entropy]

lemma restricted_affords (R : Run P) (j : Bool) :
    (R.restrictedFactor j).Affords (-log (R.limitingDen j)) :=
  Typical.pure _ fun v => AtMost.of_tendsto (R.restricted_cost_limit j v)

theorem Factor.charge_bound {a : R.Factor j} (h : a.Affords b) (k : ℕ) :
    Typical (R.sample k) (fun v =>
      AtMost (fun i => a.charge i (v i)) (k * (weightPrice s j * b))) := by
  have hx : Typical (R.sample k) (fun v =>
      ∀ l, AtMost (fun i => a.entropy i (v i l)) b) := Typical.coordinates h k
  apply (hx.and (a.charge_prob k).typical).mono
  intro v hv
  have ht := (AtMost.total (u := fun l i => a.entropy i (v i l)) hv.1).const_mul
    (weightPrice_nn s j)
  rw [mul_left_comm] at ht
  exact ht.absorb hv.2

end Subthree.Run
