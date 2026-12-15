import Subthree.RunOverlap

/-! Realize the list projection on its own, without any assumption
about the second family. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Generator
variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]

theorem Admissible.project_family {G : Set (Generator I J n)} (hg : Admissible G)
    {B : Type} [Fintype B] (D : B → RowOp I n) (hd : ∀ j, Preserves (D j) G) :
    ∃ E : Projector I, ∀ j, target G (D j) = E.right I (D j).elem := by
  choose E _ he using fun m => hg.approx D hd (allowance_pos m)
  choose X hx using fun j => representative (target G (D j))
  let p m i := ∀ j, (E m).meets (D j) (X j) m i
  have hm (m : ℕ) : ∀ᶠ i in U, p m i := by
    apply eventually_all.mpr
    intro j
    apply Projector.often
    rw [hx]
    exact he m j
  obtain ⟨k,hk,_,h⟩ := Ultra.select p hm
  refine ⟨Projector.diagonal E k,fun j => ?_⟩
  rw [← hx]
  exact Projector.exact_action hk (h.mono fun i hi => hi j)

end Generator
end Subthree.Frob
