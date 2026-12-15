import Subthree.PickCorrection

/-! A set of already processed blocks can be enlarged by any nonempty block contained in none of them. -/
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

variable {P Q : Matrix (Key B I) (Key B I) ℝ}
  (h : Initial μ t Z N L₀ a F) (hu : Fitted μ t u Z R N L₀ d G)

include h hu

theorem extend_fitted (hb : B.Nonempty) (hn : ∀ S ∈ R, ¬ B ⊆ S) :
    ∃ v, Fitted μ t v Z (insert B R) N L₀ (nextBudget a d G) (nextEnvelope G) := by
  obtain ⟨Q,P,hc,hr⟩ := revise_fixed h hu hb (fun e => hn B e Subset.rfl)
  let z := correction μ Q P (oneRow u B)
  have hd := next_ge a d G
  refine ⟨revise u B z,?_,?_,revise_envelope hb hu.moment hc.envelope,
    fun _ hs => revise_displacement h hu hb hc hs,hu.nonneg.trans hd⟩
  · intro S hs
    rcases mem_insert.mp hs with rfl|he
    · exact hr
    · have hg : S ≠ B := fun e => hn S he (by rw [e])
      have hh (i : W) : revise u B z i S = u i S := revise_only i S hg
      simp only [revise_skip (hn S he),hh]
      exact (hu.fixed S he).mono hd h.pos.le
  · intro S hs i
    have he : S ≠ B := fun e => hs (mem_insert.mpr (.inl e))
    exact (revise_only i S he).trans (hu.untouched S (fun hr => hs (mem_insert_of_mem hr)) i)

end Slots

end Subthree.Frob
