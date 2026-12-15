import Subthree.ProjectorDiagonal

/-! Exact common right factors for two orthogonal generated spaces. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]

variable [∀ i, DecidableEq (L i)]
namespace Generator
variable {G : Set (Generator I J n)} {H : Set (Generator I L n)}
  {B : Type} [Fintype B]

theorem Admissible.simultaneous (hg : Admissible G) (hh : Admissible H)
    (ho : generated G ≤ (generated H)ᗮ) (D : B → RowOp I n)
    (hd : ∀ j, Preserves (D j) G) (hd' : ∀ j, Preserves (D j) H) :
    ∃ E F : Projector I, (∀ i, E.P i * F.P i = 0) ∧
      ∀ j, target G (D j) = E.right I (D j).elem ∧
           target H (D j) = F.right I (D j).elem := by
  choose E F hp hq using fun m => hg.two_approx hh ho D hd hd' (allowance_pos m)
  choose X hx using fun j => representative (target G (D j))
  choose Y hy using fun j => representative (target H (D j))
  let p m i := ∀ j, (E m).meets (D j) (X j) m i ∧ (F m).meets (D j) (Y j) m i
  have hm : ∀ m, ∀ᶠ i in U, p m i := by
    intro m
    apply eventually_all.mpr
    intro j
    apply Eventually.and
    · apply Projector.often
      rw [hx]
      exact (hq m j).1
    · apply Projector.often
      rw [hy]
      exact (hq m j).2
  obtain ⟨k,hk,_,he⟩ := Ultra.select p hm
  refine ⟨Projector.diagonal E k,Projector.diagonal F k,fun i => hp (k i) i,fun j => ?_⟩
  rw [← hx,← hy]
  exact ⟨Projector.exact_action hk (he.mono fun i hi => (hi j).1),
    Projector.exact_action hk (he.mono fun i hi => (hi j).2)⟩

end Generator
end Subthree.Frob
