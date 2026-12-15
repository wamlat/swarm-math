import Subthree.WindowJoint

/-! The event of selecting exactly the full population becomes the empty-window event before inserting the tuple. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {m : ℕ} {H : (Fin k → Space) → ℝ≥0∞}
open ProbabilityTheory
variable {F : Ω → Ξ} {A : Set Ξ} {B : Set ℝ≥0∞}

def Paths.record (D : Paths Ω) (r : ℕ) (S : Set Space) (F : Ω → Ξ) (n : ℕ)
    (z : Ω × (Fin m → Space)) := (F z.1,(D.population r S z.1:ℝ≥0∞) + n,z.2)

lemma Paths.record_meas (D : Paths Ω) (r m : ℕ) (hs : MeasurableSet S) (hf : Measurable F)
    (n : ℕ) : Measurable (D.record (m := m) r S F n) := by
  have he := (measurable_of_countable (fun j : ℕ => (j:ℝ≥0∞))).comp (D.population_meas r hs)
  exact (hf.comp measurable_fst).prodMk
    (((he.comp measurable_fst).add measurable_const).prodMk measurable_snd)

omit [MeasurableSpace Ξ] in
lemma Paths.record_slice (D : Paths Ω) (r : ℕ) (S : Set Space) (F : Ω → Ξ) (n l : ℕ)
    (A : Set Ξ) (C : Set (Fin m → Space)) :
    D.record r S F n ⁻¹' (A ×ˢ {(↑(l+n) : ℝ≥0∞)} ×ˢ C) =
      D.slice r S l (F ⁻¹' A) ×ˢ C := by
  ext z
  simp only [record,slice,Set.mem_preimage,Set.mem_prod,Set.mem_inter_iff,Set.mem_singleton_iff,
    ← Nat.cast_add,Nat.cast_inj,Nat.add_right_cancel_iff,and_assoc]

end Subthree.Frob.Prefix
