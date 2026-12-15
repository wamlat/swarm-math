import Subthree.SurfaceBridge
import Subthree.LevelEqual

/-! The two conditions still needed at a maximizer of the Gaussian problem. -/
noncomputable section
namespace Subthree
open Regular Numeric Marginal

namespace Regular.Box
open Set

def AtLevel {m : ℕ} (w : Fin m → ℝ) : Prop :=
  ∃ L : Level w, ∃ h : L.Balanced, Negative (L.surface h).D

def LevelInput : Prop :=
  ∀ d ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, ∀ (n : ℕ) (y a : Fin n → ℝ),
  Best d t y a → ∀ s : Finset (Fin n), 0 < s.card → (∀ i, i ∈ s ↔ 0 < a i) →
    AtLevel (take s (fun i => a i/(1+t*a i)))

theorem from_level (h : LevelInput) : SurfaceInput := by
  intro d hd t ht n y a hb s hs he
  obtain ⟨L,b,hm⟩ := h d hd t ht n y a hb s hs he
  exact ⟨L.tau,L.surface b,L.critical b hm,L.angular b⟩

end Regular.Box

theorem of_level_tests (fourier : FourierBounds) (level : Box.LevelInput)
    (tests : Tests gammaFamily normalBell)
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (represent : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Represented)
    (uses : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      Uses (build P hp r) cost) : Conclusion :=
  of_surface_tests fourier (Box.from_level level) tests build represent uses

end Subthree
