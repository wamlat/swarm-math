import Subthree.PrefixHistory

/-! Multiplicity of a given finite mark is a discrete function of the ordered record. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable [∀ i, Nonempty (W i)]
  {Ω : Type} [MeasurableSpace Ω] {Y : Point (Pair W) → Ω} {H : Ω → History}

def Snapshot.count (T : Snapshot r) (a : Mark r) : ℕ :=
  (univ.filter fun k => T.tags k = a).card

lemma Snapshot.in_count (T : Snapshot r) (a : Mark r) (k : Fin T.size) :
    k ∈ (univ.filter fun l => T.tags l = a) ↔ T.tags k = a := by
  rw [mem_filter,and_iff_right (mem_univ _)]

omit [∀ i, Nonempty (W i)] in
lemma count_eq (B : Input μ n) (r i : ℕ) (w : Pair W i) (a : Mark r) :
    (snapshot B r i w).count a =
      (lists B r true).multiplicity (lists B r false) (order B r) (markOf B r) a i w := by
  let e := enumerate B r i w
  apply card_bij (fun k _ => (e.symm k).val)
  · intro k hk
    exact (Lists.mem_kind _ _).mpr ⟨(e.symm k).property,(Snapshot.in_count _ _ _).mp hk⟩
  · exact fun _ _ _ _ ht => e.symm.injective (Subtype.ext ht)
  intro l hl
  obtain ⟨ha,ht⟩ := (Lists.mem_kind _ _).mp hl
  refine ⟨e ⟨l,ha⟩,(Snapshot.in_count _ _ _).mpr ?_,?_⟩
  · change profile B r i w (e.symm (e ⟨l,ha⟩)).val = a
    rw [e.symm_apply_apply]
    exact ht
  rw [e.symm_apply_apply]

lemma Captures.count (h : Captures B Y H) (r : ℕ) (a : Mark r) :
    Recorded μ Y ((lists B r true).multiplicity (lists B r false) (order B r) (markOf B r) a)
      (fun ω => (H ω r).count a) := by
  refine ⟨(measurable_of_countable (fun T : Snapshot r => T.count a)).comp (h r).meas,?_⟩
  filter_upwards [(h r).exact_value] with x hx
  filter_upwards [hx] with i hi
  rw [← hi,count_eq]

end Subthree.Frob.Prefix
