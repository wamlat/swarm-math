import Subthree.RunTypicalExcess

/-! A common fixed cutoff and degree suffice when moment, clipping and price tests hold for typical Gaussian samples. -/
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
variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)
open MeasureTheory Regular
variable {f : ScalarTest}
open Regular.Frame
open Ent.Normal (pair_inner pair_norm)
variable {g : ScalarTest} {r c : ℝ} {x z : ℝ → (ℕ → ℝ) → ℝ}
variable {K D₀ : ℝ} {F₁ F₂ : Sample → ℝ}
open scoped Classical
variable {A₁ A₂ : Set Sample}
variable {φ : ℝ → ℝ} {n : ℕ} {N : ℝ}

def MixedHierarchy.TypicalTrials (t b : ℝ) (C : ℕ → ℝ) (m : ℕ) (ε : ℝ) :=
  ∃ N : ℝ, 0 ≤ N ∧ ∃ n : ℕ,
    (∀ p ≤ m, ∀ᶠ X in G.typical, X.trial t (n+1) (fun z => (clipped N z)^(2*p)) ≤ C p + 1/2) ∧
    (∀ L : ℝ, 0 < L → ∀ᶠ X in G.typical, X.trial t (n+1) (cappedError N L) ≤ ε/32) ∧
    (∀ᶠ X in G.typical, X.trial t (n+1) (fun z => Ent.xlog (clipped N z)) ≤ b + ε/4)

theorem MixedHierarchy.reference_of_typical (he : 0 < ε)
    (ht : G.TypicalTrials t b C m ε) : G.ReferenceTrials t b C m ε := by
  obtain ⟨N,hN,n,hp,hf,hg⟩ := ht
  refine ⟨N,hN,n,?_⟩
  intro L hL
  have ha (p : Fin (m+1)) := G.typical_excess (BoundedTest.energy hN p)
    (hp p (Nat.le_of_lt_succ p.isLt)) zero_lt_one
  have hb := G.typical_excess (t := t) (n := n+1) (b := 0)
    (BoundedTest.error N hL.le) (ε := ε/16)
    (by rw [zero_add,show ε/16/2 = ε/32 by ring]; exact hf L hL) (by positivity)
  have hc := G.typical_excess (t := t) (n := n+1) (b := b)
    (BoundedTest.entropy hN) (ε := ε/2)
    (by rw [show ε/2/2 = ε/4 by ring]; exact hg) (half_pos he)
  filter_upwards [eventually_all.mpr ha,hb,hc] with k hk₁ hk₂ hk₃
  filter_upwards [eventually_all.mpr hk₁,hk₂,hk₃] with l hl₁ hl₂ hl₃
  intro hkl
  filter_upwards [eventually_all.mpr (fun p => hl₁ p hkl),hl₂ hkl,hl₃ hkl] with i hi hj hz B
  exact ⟨fun p hm => hi ⟨p,Nat.lt_succ_of_le hm⟩ B,hj B,hz B⟩

end Subthree.Run
