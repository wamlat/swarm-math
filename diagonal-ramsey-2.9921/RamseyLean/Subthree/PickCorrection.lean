import Subthree.ReviseDisplacement

/-! Use the seed only for unchanged table entries. A singleton has no lower order contributions. -/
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

lemma pick_correction (hn : B ∉ R) :
    ∃ Q P : Matrix (Key B I) (Key B I) ℝ,
      Correction μ (oneRow u B) Q P G a N L₀ ∧
      Resolved μ B (fun i => oneRow u B i + correction μ Q P (oneRow u B) i)
        (fun i => u i B + correction μ Q P (oneRow u B) i) N L₀ (codePrice a G) := by
  apply resolve_entry h.nonneg h.pos h.scale h.slots (hu.moment B)
  · intro hb
    rw [singleton_row hb]
    refine ⟨rfl,?_⟩
    simp only [hu.untouched B hn]
    exact h.seed.singleton B hb
  · intro hb
    funext i
    rw [hu.untouched B hn,h.seed.higher B hb,Pi.zero_apply]

lemma revise_fixed (hb : B.Nonempty) (hn : B ∉ R) :
    ∃ Q P : Matrix (Key B I) (Key B I) ℝ,
      Correction μ (oneRow u B) Q P G a N L₀ ∧
      let v := revise u B (correction μ Q P (oneRow u B))
      Resolved μ B (oneRow v B) (fun i => v i B) N L₀ (nextBudget a d G) := by
  obtain ⟨Q,P,hc,hr⟩ := pick_correction h hu hn
  refine ⟨Q,P,hc,?_⟩
  dsimp only
  simp only [revise_here hb,revise_at]
  exact hr.mono (le_max_left _ _) h.pos.le

end Slots

end Subthree.Frob
