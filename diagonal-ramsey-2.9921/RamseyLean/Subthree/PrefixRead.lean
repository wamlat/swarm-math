import Subthree.PrefixTotal

/-! The recorded marks sum to the original binary match observable, simultaneously for every input list. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable [∀ i, Nonempty (W i)]
  {Ω : Type} [MeasurableSpace Ω] {Y : Point (Pair W) → Ω} {H : Ω → History}

lemma Captures.total (h : Captures B Y H) (hn : Tendsto n U atTop) (j : Fin (r+1)) :
    Recorded μ Y (hits (B j.val)) (fun ω => (H ω r).total j) := by
  refine ⟨(measurable_of_countable (fun T : Snapshot r => T.total j)).comp (h r).meas,?_⟩
  have hc := Lists.clustered (lists B r true) (lists B r false) rfl hn
  filter_upwards [(h r).exact_value,hc] with x hx he
  obtain ⟨m,hm⟩ := he.exists
  filter_upwards [hx,hm] with i hi ht
  rw [← hi]
  exact (total_eq ht j).symm

def readout (H : History) (j : ℕ) : ℝ := (H j).total (Fin.last j)

theorem Captures.observed (h : Captures B Y H) (hn : Tendsto n U atTop) (j : ℕ) :
    Observed μ Y (Lists.paired (((B j).rows true).matchKernel ((B j).rows false)))
      (fun ω => readout (H ω) j) := by
  have ht := (h.total hn (Fin.last j)).count
  have he : (fun i w => (hits (B j) i w:ℝ)) =
      Lists.paired (((B j).rows true).matchKernel ((B j).rows false)) := by
    funext i w
    exact Lists.found_eq ((B j).binary true) ((B j).binary false) i w
  rw [← he]
  exact ht

end Subthree.Frob.Prefix
