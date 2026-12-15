import Subthree.UniformSchedule

/-! Turn a large mean Schatten fourth power into two projections with uniform bounds. -/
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

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

theorem two_projections (hs : Schedule D K₁ M B ξ C ε)
    (h : SplitBounds A n D K₁) (hf : Confined A F G)
    (hn : 0 < n) (hd : 0 < D) (hm : 0 < M) (hξ : 0 < ξ)
    (hx : gramMoment μ x 4 ≤ M) (hx₆ : gramMoment μ x 6 ≤ M)
    (hw : gramMoment μ w 4 ≤ B) (hy : gramMoment μ y 4 ≤ B)
    (hA : n*ξ < strength μ A x) : Wins μ w y A F G n C ε := by
  obtain ⟨γ,t,r,hg,ht,hr,hγ,hc,he,rfl,rfl⟩ := hs
  have hl : n*γ < recovery μ A x := hγ.symm ▸ h.recover hn hd hx hm hξ hA
  obtain ⟨U,hu,h₁⟩ := h.retain_cap hn ht hc (h.sixth_bound hx₆) hl
  obtain ⟨Z,hz⟩ := h.one_pair hn ht (by positivity) hx hw hy hu h₁
  rw [← he] at hz
  exact h.two_supports hf hn hz (by positivity) ht hr


end Localize

end Residual

end Subthree.Frob
