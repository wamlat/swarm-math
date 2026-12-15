import Subthree.FitBlocks

/-! Read off the centered rows, constant endpoints and individual codes from the completed induction. -/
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

variable (h : Initial μ t Z N L₀ a F) (hu : Fitted μ t u Z (allBlocks A) N L₀ d G)

def blockCount (A : Type) [Fintype A] [DecidableEq A] := (allBlocks A).card

include h in
theorem Initial.complete :
    ∃ u, Fitted μ t u Z (allBlocks A) N L₀
      (fittedBudget a F (blockCount A)) (fittedEnvelope F (blockCount A)) :=
  h.fit rfl (fun _ hs => mem_allBlocks.mp hs)

include hu in
lemma Fitted.resolved (hs : S.Nonempty) :
    Resolved μ S (oneRow u S) (fun i => u i S) N L₀ d :=
  hu.fixed S (mem_allBlocks.mpr hs)

include h hu in
lemma Fitted.empty (i j : W) : u i ∅ = u j ∅ := by
  have he : (∅ : Finset A) ∉ allBlocks A := by simp [mem_allBlocks]
  rw [hu.untouched _ he,hu.untouched _ he,h.seed.higher _ (by simp),h.seed.higher _ (by simp)]

include hu in
lemma Fitted.full (hm : (univ : Finset A).Nonempty) (i j : W) :
    u i univ = u j univ :=
  (hu.resolved hm).full rfl i j

include hu in
lemma Fitted.code (hs : S ∈ cuts univ) :
    Code μ (fun i => u i S) (discount L₀ S) N L₀ d :=
  (hu.resolved (cut_left hs)).code (Finset.ssubset_iff_subset_ne.mp (mem_cuts.mp hs).2).2

end Slots

end Subthree.Frob
