import Subthree.RawContraction

/-! Uniform qualitative interpolation for ordinary multilinear forms with two nonempty colors. -/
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

variable {X : A → W → Vec I} {i j : A}

structure Inputs (μ : Weights W) (Z : Matrix J (A → I) ℝ) (X : A → W → Vec I)
    (N a : ℝ) (F : ℕ → ℝ) : Prop where
  moment : ∀ i, Envelope μ (X i) F
  size : ∀ i, energy μ (X i) ≤ a*N
  tensor : ‖Z‖ ≤ a*N
  operator : ∀ S, S.Nonempty → Op (slice Z S) a

def MonoCuts (μ : Weights W) (Z : Matrix J (A → I) ℝ) (X : A → W → Vec I)
    (D : Finset A) (N L₀ a : ℝ) :=
  ∀ S ∈ cuts univ, (Sᶜ ⊆ D ∨ Sᶜ ⊆ Dᶜ) → partialCost μ Z X S ≤ a*N/L₀

theorem interpolate {δ : ℝ} (hδ : 0 < δ) (C c : ℝ) (ha : 0 ≤ a) (F : ℕ → ℝ)
    (hi : i ∈ D) (hj : j ∉ D) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ N : ℝ, 2*L₀ ≤ N →
      ∀ {W I J : Type} [Fintype W] [Fintype I] [Nonempty I] [Fintype J]
        {μ : Weights W} {Z : Matrix J (A → I) ℝ} {X : A → W → Vec I} {x : W → Vec J},
      Source μ x N c C → Inputs μ Z X N a F → MonoCuts μ Z X D N L₀ a →
      |rowSignal μ x (evaluate Z X)| < δ*N := by
  obtain ⟨L₀,hl,hh⟩ := interpolate_seed hδ C c ha (rawBudget A F) hi hj
  refine ⟨L₀,hl,?_⟩
  intro N hn W I J _ _ _ _ μ Z X x hx h hs
  apply hh N hn hx (raw_seed h.moment h.size) h.tensor h.operator
  · intro S he hm
    rw [single_raw]
    exact hs S he hm
  · have hL : 0 ≤ L₀ := by linarith
    have hN : 0 ≤ N := by linarith
    simpa only [finish_raw,sub_self,energy,norm_zero,zero_pow (by decide : 2 ≠ 0),
      Weights.mean_const] using div_nonneg (mul_nonneg ha hN) hL

end Slots

end Subthree.Frob
