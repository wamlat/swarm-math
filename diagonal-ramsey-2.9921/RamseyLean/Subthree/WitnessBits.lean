import Subthree.ExpansionRare

/-! A column needs only its central membership bit and the adjacency bits along the sampled path. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


abbrev Bits (N : ℕ) := Bool × (Fin N → Bool)

def bits (i : ℕ) (l : Bool) (v : Path R i) (y : R.Col i) : Bits (count R i) := by
  classical
  exact (decide (d.central i l y),fun a => decide (R.block l i (v a) y = 1))

lemma same_bits {v : Path R i} {y z : R.Col i} (h : d.bits i l v y = d.bits i l v z) :
    d.central i l y = d.central i l z ∧
    ∀ a, R.bias d.j d.t l i (v a) y = R.bias d.j d.t l i (v a) z := by
  have hc := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  constructor
  · apply propext
    simpa [bits] using hc
  intro a
  have he : R.block l i (v a) y = 1 ↔ R.block l i (v a) z = 1 := by
    simpa [bits] using congrFun hb a
  have hx : R.block l i (v a) y = R.block l i (v a) z := by
    rcases R.binary l i (v a) y with hy|hy
    · rcases R.binary l i (v a) z with hz|hz
      · exact hy.trans hz.symm
      linarith only [he.mpr hz,hy]
    exact hy.trans (he.mp hy).symm
  rw [bias,bias,restricted,restricted,hx]


end DeletionWitness

end Subthree.Run
