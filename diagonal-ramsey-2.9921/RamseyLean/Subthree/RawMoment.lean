import Subthree.PartialWordGram

/-! A single majorant for the ordinary products follows from the input moment bounds. -/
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

def wordBudget (F : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | r+1 => productEnvelope F (wordBudget F r)

omit [Fintype A] [Nonempty I] in
lemma partial_moment (hx : ∀ i, Envelope μ (X i) F) (S : Finset A) :
    Envelope μ (partialWord X S) (wordBudget F S.card) := by
  induction S using Finset.induction_on with
  | empty =>
    intro p
    simp only [gramMoment,kernel,partial_inner,prod_empty,one_pow,Weights.avg_const,
      card_empty,wordBudget,le_refl]
  | @insert i S hi ih =>
    intro p
    rw [card_insert_of_notMem hi,wordBudget]
    exact (partial_step μ X hi p).trans (add_le_add (hx i _) (ih _))

def rawBudget (A : Type) [Fintype A] [DecidableEq A] (F : ℕ → ℝ) (p : ℕ) :=
  ∑ S : Finset A, |wordBudget F S.card p|

lemma raw_seed (hx : ∀ i, Envelope μ (X i) F) (he : ∀ i, energy μ (X i) ≤ a*N) :
    Seed μ (rawTable X) N a (rawBudget A F) := by
  refine ⟨?_,?_,?_⟩
  · intro S
    rw [raw_row]
    apply (partial_moment hx S).mono
    intro p
    exact (le_abs_self _).trans
      (single_le_sum (f := fun S : Finset A => |wordBudget F S.card p|)
        (fun _ _ => abs_nonneg _) (mem_univ S))
  · intro S hs
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
    simp only [rawTable,hs,ite_true,partial_energy]
    exact he i
  · intro S hs i
    rw [rawTable,ite_eq_right hs]

end Slots

end Subthree.Frob
