import Subthree.GridMeshSize

/-! Kernel checks of the row slack. They compare the recorded
intermediate targets with the required strict thresholds. The
intermediate targets themselves require a separate lower bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Arithmetic
open Numeric Kernel

def unit (m : ℕ) := ratio m (2^46)
def target (v : ℕ) := ratio v 100000000
def capPair := ratio 27 100
def capSolo := ratio 7 100

def pairCharge (w : PairRow) :=
  charge (ratio w.i 50) (ratio w.j 50) capPair 5 5 pairDen
def soloCharge (w : SoloRow) :=
  charge (ratio w.i 1000) 0 capSolo 1 0 soloDen

def testPair (w : PairRow) :=
  decide (-62 ≤ w.k ∧ w.k ≤ 62) &&
    (target w.value + pairCharge w).lt (unit w.intermediate)

def testSolo (w : SoloRow) :=
  decide (0 ≤ w.k ∧ w.k ≤ 70) &&
    (target w.value + soloCharge w).lt ((ratio w.k.toNat 2000).elo * unit w.intermediate)

set_option maxHeartbeats 2000000 in
theorem check_pair : pairs.all testPair = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem check_solo : solo.all testSolo = true := by decide +kernel


end Arithmetic

end Sampling

end Subthree.Marginal.Extreme
