import Subthree.PriceRows
import Subthree.PriceBridge
import Subthree.NormalQuantile

/-! Coverage of both families of prices by the indexed rows. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

set_option maxRecDepth 60000
set_option maxHeartbeats 80000000

lemma count : singles.length = 324 := by decide +kernel

def Covered (P : Point → Prop) : Prop :=
  ∀ i, i < 1324 → ∀ z ∈ row i, P z

lemma in_grid {i j : ℕ} (hi : i < 1000) (hj : j < 100) (h : 0 < Tariff.raw rates i j) :
    Tariff.point rates i j ∈ row i := by
  have hne : rates i ≠ 0 := by
    intro he
    simp [Tariff.raw,he,slot] at h
  rw [row,ite_eq_left hi,ite_eq_right hne]
  exact List.mem_map.mpr ⟨j,List.mem_filter.mpr
    ⟨List.mem_range.mpr hj,decide_eq_true h⟩,rfl⟩

lemma in_singles {z : Point} (hz : z ∈ singles) : ∃ i < 1324, z ∈ row i := by
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hz
  obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp hk
  rw [count] at h
  refine ⟨k+1000,by omega,?_⟩
  rw [row,ite_eq_right (by omega : ¬ k+1000 < 1000),Nat.add_sub_cancel,
    Option.mem_toList]
  exact hk

theorem of_covered (hs : Covered (fun p => p.Small gammaFamily))
    (ht : Covered (fun p => p.Tail normalBell)) : Tests gammaFamily normalBell := by
  have hh (i) (hi : i < 1324) (x) (h : x ∈ row i) : x.Tests gammaFamily normalBell :=
    ⟨hs i hi x h,ht i hi x h⟩
  constructor
  · intro i hi j hj h
    exact hh i (by omega) _ (in_grid hi hj h)
  intro x hx
  obtain ⟨i,hi,h⟩ := in_singles hx
  exact hh i hi x h

end Enclose
end Subthree.Regular
