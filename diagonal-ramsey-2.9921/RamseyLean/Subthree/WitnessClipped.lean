import Subthree.WitnessBits

/-! Even after restricting to safe triples, the entire row test is determined by the same finite column pattern. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def increments (i : ℕ) (l : Bool) (v : Path R i) (u : R.Row i) (y : R.Col i) (r : Round R i) :=
  d.blockInc i l r v u y

def tail (i : ℕ) (l : Bool) (v : Path R i) (u : R.Row i) (y : R.Col i) :=
  Expansion.rest univ (d.increments i l v u y) (d.central i l y)

def goodMass (i : ℕ) (v : Path R i) (u : R.Row i) :=
  hit (d.Good i v u) * d.mass i u

def clipped (i : ℕ) (l : Bool) (v : Path R i) (u : R.Row i) (y : R.Col i) :=
  hit (0 < (d.σ i).mass u ∧ d.Good i v u ∧ d.Safe i l v u y) * (d.mass i u * d.tail i l v u y)

lemma follows (i : ℕ) (l : Bool) (v : Path R i) :
    Pattern.Follows (d.bits i l v) (d.clipped i l v) := by
  intro y z h u
  obtain ⟨hc,he⟩ := d.same_bits h
  have hi (r : Round R i) (b : Slot R i) :
      R.bias d.j d.t l i (v (index r b)) y = R.bias d.j d.t l i (v (index r b)) z :=
    he (index r b)
  have hs : d.Safe i l v u y = d.Safe i l v u z := by
    simp only [Safe,portion,Sampling.block,hi]
  have ht : d.increments i l v u y = d.increments i l v u z := by
    funext r
    simp only [increments,blockInc,blockTerm,Sampling.block,Sampling.factors,increment,
      Sampling.term,H,columnFactor,hi]
  rw [clipped,clipped,hs,tail,tail,ht,hc]


end DeletionWitness

end Subthree.Run
