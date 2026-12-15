import Subthree.PathSigned

/-! The graph match observables are ordinary point sums of the integer mark coordinates. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {f g : Space → ℝ}

def coord (i : ℕ) (y : Space) : ℝ := y i

lemma coord_meas (i : ℕ) : Measurable (coord i) :=
  (measurable_of_countable (fun j : ℕ => (j:ℝ))).comp (measurable_pi_apply i)

lemma coord_zero (i : ℕ) {y : Space} (hy : y ∉ visible i) : coord i y = 0 := by
  have hh : cut i y = 0 := of_not_not hy
  have he : y i = 0 := congrFun hh (Fin.last i)
  rw [coord,he,Nat.cast_zero]

lemma coord_nn (i : ℕ) (y : Space) : 0 ≤ coord i y := Nat.cast_nonneg _

lemma Paths.coord_read (D : Paths Ω) (r : ℕ) (ω : Ω) :
    D.total r Set.univ (coord r) ω = readout (D.data ω) r := by
  rw [total,members_all,sum_range,readout,Snapshot.total,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  exact congrArg Nat.cast (congrFun (D.cut_at r ω j) (Fin.last r))

lemma Paths.total_same (D : Paths Ω) (h : r ≤ s) (hz : ∀ y ∉ visible r, f y = 0)
    (ω : Ω) : D.total r Set.univ f ω = D.total s Set.univ f ω := by
  apply sum_subset (D.members_mono h Set.Subset.rfl ω)
  intro k _ hk
  exact hz _ fun hv => hk ((D.mem_members _ _ _ _).mpr ⟨hv,Set.mem_univ _⟩)

theorem Paths.read (D : Paths Ω) (h : r ≤ s) (ω : Ω) :
    D.total s Set.univ (coord r) ω = readout (D.data ω) r := by
  rw [← D.total_same h (fun _ => coord_zero r) ω,D.coord_read]

end Subthree.Frob.Prefix
