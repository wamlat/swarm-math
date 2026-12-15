import Subthree.ReviseEnvelope

/-! Keep each processed block centered and encoded while tracking all row moments and output changes. -/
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

structure Initial (μ : Weights W) (t : W → Table A I) (Z : Matrix J (A → I) ℝ)
    (N L₀ a : ℝ) (F : ℕ → ℝ) : Prop where
  seed : Seed μ t N a F
  tensor : ‖Z‖ ≤ a*N
  operator : ∀ S, S.Nonempty → Op (slice Z S) a
  nonneg : 0 ≤ a
  scale : 1 ≤ L₀
  size : L₀ ≤ N
  slots : (univ : Finset A).card ≠ 1

lemma Initial.pos (h : Initial μ t Z N L₀ a F) : 0 < N :=
  (zero_lt_one.trans_le h.scale).trans_le h.size

structure Fitted (μ : Weights W) (t u : W → Table A I) (Z : Matrix J (A → I) ℝ)
    (R : Finset (Finset A)) (N L₀ d : ℝ) (G : ℕ → ℝ) : Prop where
  fixed : ∀ S ∈ R, Resolved μ S (oneRow u S) (fun i => u i S) N L₀ d
  untouched : ∀ S ∉ R, ∀ i, u i S = t i S
  moment : ∀ S, Envelope μ (oneRow u S) G
  error : ∀ S, S.Nonempty → displacement μ t u Z S ≤ d*N/L₀
  nonneg : 0 ≤ d

lemma Initial.start (h : Initial μ t Z N L₀ a F) :
    Fitted μ t t Z ∅ N L₀ 0 F := by
  refine ⟨by simp,fun _ _ _ => rfl,h.seed.moment,?_,le_rfl⟩
  intro S _
  rw [displacement_self,zero_mul,zero_div]

def nextBudget (a d : ℝ) (G : ℕ → ℝ) :=
  max (codePrice a G) (max d (2*(d+changePrice a a a G G)))

lemma next_ge (a d : ℝ) (G : ℕ → ℝ) : d ≤ nextBudget a d G :=
  (le_max_left _ _).trans (le_max_right _ _)

end Slots

end Subthree.Frob
