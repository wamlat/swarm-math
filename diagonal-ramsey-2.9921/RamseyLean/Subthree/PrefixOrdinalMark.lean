import Subthree.PrefixGapTransfer

/-! A leader of the original prefix stays at the same ordinal when more lists are added. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {q j l d : ℕ}
variable [∀ i, Nonempty (W i)]
  {Ω : Type} [MeasurableSpace Ω] {Y : Point (Pair W) → Ω} {H : Ω → History}
  {V : Paths Ω} {f g : Field B q} {X Z : Point (Pair W) → ℕ → ℝ}

def markField (B : Input μ n) (h : q ≤ r) (p : Mark r → ℝ) : Field B q :=
  fun i l w v => p (profile B r i (w,v) (embed B h i l))

omit [∀ i, Nonempty (W i)] in
lemma read_mark (h : q ≤ r) (p : Mark r → ℝ) (hl : l < (snapshot B q i w).size) :
    readAt B q (markField B h p) l i w = p ((snapshot B r i w).entry l) := by
  obtain ⟨a,ha,rfl⟩ := root_at hl
  rw [read_before ha,← ordinal_extend h w a,snapshot_entry ((roots_extend h w a).mpr ha)]
  rfl

theorem Captures.mark_field (hc : Captures B Y V.data) (h : q ≤ r) (p : Mark r → ℝ) :
    Follows B q (markField B h p) (extent Y V.data q)
      (fun x l => p (cut r (V.track l (Y x)))) := by
  filter_upwards [(hc q).exact_value,(hc r).exact_value] with x hx hy
  intro l hl
  apply tendsto_const_nhds.congr'
  filter_upwards [hx,hy] with i hi hj
  rw [sampled,read_mark h p (by rwa [hi] : l < (snapshot B q i (x.val i)).size),
    hj,V.cut_track]

end Subthree.Frob.Prefix
