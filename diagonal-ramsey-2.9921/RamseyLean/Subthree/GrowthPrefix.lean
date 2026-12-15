import Subthree.GrowthIncrement

/-! Expose the chosen indices in their actual chronological order. Only injectivity is needed. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Growth
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t n : ℝ}

open Sampling
variable {N k : ℕ} {j : Fin k → Fin N} {r : Fin k}
  {π₀ : Weights (Fin N → W)} {D B : ℝ}

def before (j : Fin k → Fin N) (r : Fin k) := univ.filter fun t => j t < j r

lemma mem_before {t : Fin k} : t ∈ before j r ↔ j t < j r := by simp [before]

def Initial (j : Fin k → Fin N) (S : Finset (Fin k)) :=
  ∀ r ∈ S, before j r ⊆ S

lemma initial_before (j : Fin k → Fin N) (r : Fin k) : Initial j (before j r) :=
  fun _ ht _ hw => mem_before.mpr ((mem_before.mp hw).trans (mem_before.mp ht))

lemma last_step (hj : Function.Injective j) {S : Finset (Fin k)}
    (hs : Initial j S) (hn : S.Nonempty) :
    ∃ r, S = insert r (before j r) := by
  obtain ⟨r,hr,hh⟩ := exists_max_image S j hn
  refine ⟨r,?_⟩
  ext t
  rw [mem_insert,mem_before]
  constructor
  · intro ht
    exact (hh _ ht).eq_or_lt.imp_left (fun he => hj he)
  rintro (rfl|ht)
  · exact hr
  exact hs r hr (mem_before.mpr ht)


end Growth

end Subthree
