import Subthree.SamplingJoint

/-! Section 39. The independent choices select a shorter monochromatic clique. Define the row and column products on this sample space. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


abbrev Choice (R : Run P) (i : ℕ) := Round R i → Slot R i
abbrev Outcome (R : Run P) (i : ℕ) := Path R i × Choice R i

def choices (R : Run P) (i : ℕ) : Weights (Choice R i) :=
  Observe.draws (rounds (R.pwr i)) (slots R i)

def experiment (law : Weights (Path R i)) := Sampling.joint law (choices R i)

def pick (x : Outcome R i) (r : Round R i) := x.1 (index r (x.2 r))

lemma picked_clique {law : Weights (Path R i)} (h : d.Ensemble i law) (x : Outcome R i)
    (hx : 0 < (experiment law).mass x) : R.clique d.j i (pick x) := by
  have hc := (R.clique_iff d.j).mp (h.clique x.1 (joint_support hx))
  apply (R.clique_iff d.j).mpr
  intro r t hrt
  exact hc _ _ (Sampling.distinct hrt (x.2 r) (x.2 t))

def W (i : ℕ) (x : Outcome R i) (u : R.Row i) :=
  d.goodMass i x.1 u * ∏ r, d.w i (pick x r) u

def column (i : ℕ) (l : Bool) (x : Outcome R i) (y : R.Col i) :=
  d.mask i l y * ∏ r, d.H i l (pick x r) y

def A (i : ℕ) (x : Outcome R i) := (d.σ i).mean (d.W i x)
def Z (i : ℕ) (l : Bool) (x : Outcome R i) := (R.columnWeights l i).mean (d.column i l x)
def barM (i : ℕ) := (d.σ i).mean (d.mass i)


end DeletionWitness

end Subthree.Run
