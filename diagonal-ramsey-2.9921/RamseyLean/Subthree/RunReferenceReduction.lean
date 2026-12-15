import Subthree.RunReferenceBounded

/-! Use finitely many comparisons at a common pair of levels for all requested moments and the other two tests. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

variable {D H : Level R.Row}
variable {k l : ℕ} {α : ℝ} {M : Level R.Row} (G : R.MixedHierarchy E Z j α M)
variable {A : Type} [Fintype A] {p q : ℕ}
open Retain.Chaos

theorem MixedHierarchy.bounded_of_reference (hc : G.Comparison)
    (hr : G.ReferenceTrials t b C m ε) (he : 0 < ε) :
    G.BoundedTrials t b (fun p => C p + 2) m ε := by
  obtain ⟨N,hN,n,hn⟩ := hr
  refine ⟨N,hN,n,?_⟩
  intro L hL
  filter_upwards [hn L hL] with k hk
  have hp (p : Fin (m+1)) :=
    hc k (n+1) t _ (BoundedTest.energy hN p) 1 zero_lt_one
  have hf := hc k (n+1) t _ (BoundedTest.error N hL.le) (ε/16) (by positivity)
  have hg := hc k (n+1) t _ (BoundedTest.entropy hN) (ε/2) (half_pos he)
  filter_upwards [hk,eventually_all.mpr hp,hf,hg] with l hl hu hv hz
  intro hkl
  filter_upwards [hl hkl,eventually_all.mpr (fun p => hu p hkl),hv hkl,hz hkl]
    with i hi hj hx hy B
  exact (hi B).bounded (fun p hm => hj ⟨p,Nat.lt_succ_of_le hm⟩ B) (hx B) (hy B)

end Subthree.Run
