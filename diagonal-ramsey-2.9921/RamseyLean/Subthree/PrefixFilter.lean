import Subthree.RunLocalSign

/-! The number of groups whose finite marks lie in any prescribed set is an observed local count. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable [∀ i, Nonempty (W i)]
  {Ω : Type} [MeasurableSpace Ω] {Y : Point (Pair W) → Ω} {H : Ω → History}
variable {V : Paths Ω}

def Snapshot.howMany (T : Snapshot r) (S : Set (Mark r)) :=
  (univ.filter fun k => T.tags k ∈ S).card

def selectMark (B : Input μ n) (r : ℕ) (S : Set (Mark r))
    (i : ℕ) (l : Pos B r i) (T : Finset (Pos B r i)) :=
  Lists.firstIn (order B r) i l T ∧ markOf B r i T ∈ S

omit [∀ i, Nonempty (W i)] in
lemma howMany_eq (B : Input μ n) (r i : ℕ) (w : Pair W i) (S : Set (Mark r)) :
    (snapshot B r i w).howMany S =
      ((lists B r true).localSet (lists B r false) (selectMark B r S) i w).card := by
  let e := enumerate B r i w
  have he (l : Pos B r i) :
      l ∈ (lists B r true).localSet (lists B r false) (selectMark B r S) i w ↔
        l ∈ roots B r i w ∧ profile B r i w l ∈ S := by
    rw [Lists.localSet,mem_filter,root_iff,selectMark,and_assoc]
    rfl
  apply card_bij (fun k _ => (e.symm k).val)
  · exact fun _ hk => (he _).mpr ⟨(e.symm _).property,(mem_filter.mp hk).2⟩
  · exact fun _ _ _ _ ht => e.symm.injective (Subtype.ext ht)
  intro l hl
  obtain ⟨ha,ht⟩ := (he l).mp hl
  refine ⟨e ⟨l,ha⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · change profile B r i w (e.symm (e ⟨l,ha⟩)).val ∈ S
    rw [e.symm_apply_apply]
    exact ht
  rw [e.symm_apply_apply]

lemma Captures.filter (h : Captures B Y H) (r : ℕ) (S : Set (Mark r)) :
    Observed μ Y ((lists B r true).localCount (lists B r false) (selectMark B r S))
      (fun ω => ((H ω r).howMany S:ℝ)) := by
  have hc : Recorded μ Y (fun i w => ((lists B r true).localSet (lists B r false)
      (selectMark B r S) i w).card) (fun ω => (H ω r).howMany S) := by
    refine ⟨(measurable_of_countable (fun T : Snapshot r => T.howMany S)).comp (h r).meas,?_⟩
    filter_upwards [(h r).exact_value] with _ hx
    filter_upwards [hx] with i hi
    rw [← hi,howMany_eq]
  exact hc.count

end Subthree.Frob.Prefix
