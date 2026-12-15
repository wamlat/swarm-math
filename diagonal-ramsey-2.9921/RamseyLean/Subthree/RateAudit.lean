import Subthree.RateData
import Subthree.FeeBridge

/-! The rate lookup and the comparisons with all of the numerical
witnesses are finite Boolean computations. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem audited : entries.all (Tariff.check rates) = true := by decide +kernel

def singles := entries.flatMap Tariff.extras

theorem single_range (x : Point) (h : x ∈ singles) : x.ok = true := by
  obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp h
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp audited e he)).1 x hx

theorem fees (ht : Tariff.Valid rates) (hs : ∀ x ∈ singles, x.Paid) : Fees cost := by
  intro e he
  exact Tariff.sound rates ht (List.all_eq_true.mp audited e he)
    (fun x hx => hs x (List.mem_flatMap.mpr ⟨e,he,hx⟩))

end Subthree.Regular
