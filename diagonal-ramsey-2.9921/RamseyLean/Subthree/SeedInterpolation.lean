import Subthree.FittedModel

/-! A single choice of scale works for every table initially supported on singleton blocks. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

open Tensor Coupling Overlaps Observe Residual

variable {A W I J K : Type} [Fintype A] [DecidableEq A] [Fintype W] [Fintype I]
  [Nonempty I] [Fintype J] [Fintype K] {μ : Weights W} {t u v : W → Table A I}
  {Z : Matrix J (A → I) ℝ} {B C D S : Finset A} {R T : Finset (Finset A)}
  {a b c d H N L₀ : ℝ} {G F : ℕ → ℝ} {r : ℕ}

def seedPrice (A : Type) [Fintype A] [DecidableEq A] (a : ℝ) (F : ℕ → ℝ) :=
  tablePrice A a (fittedBudget a F (blockCount A)) (fittedEnvelope F (blockCount A))

variable {i j : A}

omit [DecidableEq A] in
lemma two_slots (hi : i ∈ D) (hj : j ∉ D) : (univ : Finset A).card ≠ 1 := by
  intro h
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp h
  have he (l : A) : l = k := mem_singleton.mp (hk ▸ mem_univ l : l ∈ ({k} : Finset A))
  exact hj (((he i).trans (he j).symm) ▸ hi)

theorem interpolate_seed {δ : ℝ} (hδ : 0 < δ) (C c : ℝ) (ha : 0 ≤ a) (F : ℕ → ℝ)
    (hi : i ∈ D) (hj : j ∉ D) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ N : ℝ, 2*L₀ ≤ N →
      ∀ {W I J : Type} [Fintype W] [Fintype I] [Nonempty I] [Fintype J]
        {μ : Weights W} {Z : Matrix J (A → I) ℝ} {t : W → Table A I}
        {x y : W → Vec J},
      Source μ x N c C → Seed μ t N a F → ‖Z‖ ≤ a*N →
      (∀ S, S.Nonempty → Op (slice Z S) a) →
      SmallCuts μ t Z D N L₀ a →
      energy μ (fun i => y i-finish Z (t i)) ≤ a*N/L₀ → |rowSignal μ x y| < δ*N := by
  obtain ⟨L₀,hl,hh⟩ := interpolate_rows hδ (seedPrice A a F) C c hi hj
  refine ⟨L₀,hl,?_⟩
  intro N hn W I J _ _ _ _ μ Z t x y hx ht hz ho hs hy
  have h : Initial μ t Z N L₀ a F :=
    ⟨ht,hz,ho,ha,by linarith,by linarith,two_slots hi hj⟩
  obtain ⟨u,hu⟩ := h.complete
  obtain ⟨K,hK,z,E,hm⟩ := Fitted.model h hu ⟨i,mem_univ i⟩ hs hy
  exact hh N hn hx hm

end Slots

end Subthree.Frob
