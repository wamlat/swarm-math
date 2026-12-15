import Subthree.ApproximationStage

/-! Retain countably many moment tests on a single subsequence. Each test can then refine that subsequence. -/
noncomputable section
namespace Subthree
open Real Filter Finset Ultra Ramsey
open scoped Topology

namespace Approximation
variable {g : ℕ → Frame} {m : Ramsey.Mode} {M D a b z : ℝ} {i n : ℕ}

def Along (g : ℕ → Frame) (m : Ramsey.Mode) (M D a b z : ℝ) (L : Filter ℕ) :=
  ∀ n : ℕ, ∀ᶠ i in L, Nonempty (Stage g m M D a b z (Ultra.allowance n) i)

theorem Along.keep (h : Along g m M D a b z U) :
    Ultra.Retain (Along g m M D a b z) :=
  Ultra.Retain.schedule h

theorem Along.approx {φ : ℕ → ℕ} (h : Along g m M D a b z (Filter.map φ atTop)) :
    Nonempty (Approx (g ∘ φ) m M D a b z) := by
  have hp (k : ℕ) : ∃ i, k ≤ i ∧ Nonempty (Stage g m M D a b z (Ultra.allowance k) (φ i)) :=
    ((eventually_ge_atTop k).and (eventually_map.mp (h k))).exists
  obtain ⟨u,v,hu,hv,hg⟩ := thin hp
  let H (k : ℕ) := Classical.choice (hg k)
  have he := Ultra.allowance_limit.comp hu.tendsto_atTop
  refine ⟨⟨v,hv,fun k => (H k).data,fun k => (H k).slack,fun k => (H k).tiny,
    .of_forall (fun k => (H k).bound),?_,?_,?_,?_,?_⟩⟩
  · apply accurate he
    intro k
    rw [sub_zero]
    exact (H k).small
  · apply accurate he
    intro k
    rw [sub_zero]
    exact (H k).rare
  · exact accurate he (fun k => (H k).observed)
  · exact accurate he (fun k => (H k).counts)
  exact accurate he (fun k => (H k).correction)


end Approximation

end Subthree
