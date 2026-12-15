import Subthree.RunGraphPlain

/-! A single finite accuracy requirement for the three observed moments and the two rectangle errors. -/
noncomputable section
namespace Subthree
open Real Filter Finset Ultra Ramsey
open scoped Topology

namespace Approximation
variable {g : ℕ → Frame} {m : Ramsey.Mode} {M D a b z : ℝ} {i n : ℕ}

structure Stage (g : ℕ → Frame) (m : Ramsey.Mode) (M D a b z ε : ℝ) (i : ℕ) where
  data : Batch (g i)
  slack : ℝ
  tiny : ℝ
  bound : ∀ j, Quote (data.box j) M D m slack tiny
  small : |slack| ≤ ε
  rare : |data.size * tiny| ≤ ε
  observed : |data.total (fun r => r.hit m.which M) - a| ≤ ε
  counts : |data.total Box.mass - b| ≤ ε
  correction : |m.coeff M * data.total Box.linear - z| ≤ ε

lemma accurate {f : ℕ → ℝ} {l : ℝ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ k, |f k - l| ≤ e k) :
    Tendsto f atTop (𝓝 l) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε)] with k hk
  rw [Real.dist_eq]
  exact (h k).trans_lt hk

lemma thin {p : ℕ → ℕ → Prop} (h : ∀ k, ∃ i, k ≤ i ∧ p k i) :
    ∃ u v : ℕ → ℕ, StrictMono u ∧ StrictMono v ∧ ∀ k, p (u k) (v k) := by
  choose f hf hp using h
  have ht : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  obtain ⟨u,hu,hv⟩ := strictMono_subseq_of_tendsto_atTop ht
  exact ⟨u,f ∘ u,hu,hv,fun k => hp (u k)⟩


end Approximation

end Subthree
