import Subthree.RunTupleBound

/-! Simultaneous mass, mean-square action and logarithmic charge estimates under bounded density. -/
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

structure Factor.Success (a : R.Factor j) (S : R.Scores) (b : ℝ) (v : ∀ i, R.Tuple k i) : Prop where
  mass : Tendsto (fun i => a.mass i (v i)) U (𝓝 1)
  action : Tendsto (fun i => Weighted.energy (R.rowWeights i) fun w =>
    a.effect i (v i) w - R.totalScore S i (v i) w) U (𝓝 0)
  charge : AtMost (fun i => a.charge i (v i)) (k * (weightPrice s j * b))

theorem Factor.success {a : R.Factor j} (hs : a.Matches S) (hb : a.Affords b) (k : ℕ) :
    Typical (R.sample k) (a.Success S b) := by
  have hm := Typical.of_energy (a.mass_square k)
  have ha := Typical.of_mean (f := fun i (v : R.Tuple k i) =>
    Weighted.energy (R.rowWeights i) (fun w => a.effect i v w - R.totalScore S i v w))
    (fun _ _ => Weighted.energy_nn _ _) (Factor.effect_square k hs)
  apply (hm.and (ha.and (Factor.charge_bound hb k))).mono
  intro v hv
  refine ⟨?_,hv.2.1,hv.2.2⟩
  simpa only [sub_add_cancel,zero_add] using hv.1.add_const 1

theorem Factor.success_dominated {a : R.Factor j} (hs : a.Matches S) (hb : a.Affords b)
    {σ : ∀ i, Weights (R.Tuple k i)} {D : ℝ}
    (hd : ∀ᶠ i in U, Ent.Density (σ i) (R.sample k i) D) :
    Typical σ (a.Success S b) := (Factor.success hs hb k).dominate hd

end Subthree.Run
