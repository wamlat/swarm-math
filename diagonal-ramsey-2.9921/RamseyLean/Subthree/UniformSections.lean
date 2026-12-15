import Subthree.ForcedSection

/-! A single pair of positive section thresholds works for every projected pair coming from a fixed spectral band. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}


variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}
  {U H : Type} [Fintype U] [Fintype H]

open Slots

def jointPrior (a C : ℝ) (p : ℕ) :=
  max (Weighted.momentBound a C p) (Weighted.momentBound a C (2*p))

theorem uniform_sections (hd : 1 ≤ D) (hξ : 0 < ξ) (d b a C : ℝ) :
    ∃ M η N : ℝ, 0 < M ∧ 0 < η ∧ ∀ n : ℝ, N ≤ n →
      ∀ {I W : Type} [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
        {μ : Weights W} {x : W → Vec I} {l r : ℝ},
        Prior μ x n d b a C → 0 < l → l < r →
          Sections μ x (Band.fixed μ x n l r).z n D ξ M η := by
  obtain ⟨M,η,N,hm,he,hh⟩ := Fork.forced_section hd (half_pos hξ)
    (cutLevel D (tolerance D ξ)) a (sourcePrice d C) (jointPrior a C)
  refine ⟨M,η,N,hm,he,?_⟩
  intro n hn I W _ _ _ _ μ x l r hp hl hr P Q hP hQ h
  exact hh n hn h (source_map (prior_source hp) hP.bound)
    (((prior_envelope hp).map hP.bound).mono (fun _ => le_max_left _ _))
    (((band_envelope hp hl hr).map hQ.bound).mono (fun _ => le_max_right _ _))

end Localize

end Residual

end Subthree.Frob
