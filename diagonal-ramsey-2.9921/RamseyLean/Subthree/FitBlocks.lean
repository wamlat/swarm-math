import Subthree.ExtendFitted

/-! Remove a block of maximum size for the induction. All constants depend only on the input budgets and number of blocks. -/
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

def fittedEnvelope (F : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => F
  | r+1 => nextEnvelope (fittedEnvelope F r)

def fittedBudget (a : ℝ) (F : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | r+1 => nextBudget a (fittedBudget a F r) (fittedEnvelope F r)

theorem Initial.fit (h : Initial μ t Z N L₀ a F)
    (hr : R.card = r) (hn : ∀ S ∈ R, S.Nonempty) :
    ∃ u, Fitted μ t u Z R N L₀ (fittedBudget a F r) (fittedEnvelope F r) := by
  induction r generalizing R with
  | zero =>
    rw [Finset.card_eq_zero.mp hr,fittedBudget,fittedEnvelope]
    exact ⟨t,h.start⟩
  | succ r ih =>
    obtain ⟨B,hb,hm⟩ := R.exists_max_image card (Finset.card_pos.mp (by omega))
    have hh : (R.erase B).card = r := by rw [card_erase_of_mem hb,hr]; omega
    obtain ⟨u,hu⟩ := ih hh (fun S hs => hn S (mem_of_mem_erase hs))
    have he : ∀ S ∈ R.erase B, ¬ B ⊆ S := by
      intro S hs hsub
      obtain ⟨hne,hi⟩ := mem_erase.mp hs
      exact hne (Finset.eq_of_subset_of_card_le hsub (hm S hi)).symm
    have hx := extend_fitted h hu (hn B hb) he
    rw [insert_erase hb] at hx
    rw [fittedBudget,fittedEnvelope]
    exact hx

def allBlocks (A : Type) [Fintype A] [DecidableEq A] : Finset (Finset A) :=
  univ.erase ∅

lemma mem_allBlocks : S ∈ allBlocks A ↔ S.Nonempty := by
  simp only [allBlocks,mem_erase,mem_univ,and_true,Finset.nonempty_iff_ne_empty]

end Slots

end Subthree.Frob
