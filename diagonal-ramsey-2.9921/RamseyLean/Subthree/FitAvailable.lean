import Subthree.FittedProblem

/-! Obtain a fit with a prescribed upper spectral error from a single bound on the flat space. -/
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

variable {m : ℕ} {L₁ : Fin m → Matrix I I ℝ} {L₂ : Fin m → Matrix J J ℝ}

variable {v v' : Fin m → W → Vec I} {e e' : Fin m → W → Vec J}

variable {y' : W → Vec J}

variable {H : ℝ} {N : Matrix W W ℝ} {Z : Matrix W I ℝ}

variable [DecidableEq I] [DecidableEq J]

def Fitting (μ : Weights W) (x : W → Vec I) (J : Type) [Fintype J] [DecidableEq J]
    (n r D B ε δ τ : ℝ) :=
  ∃ f : Fitted μ x J n r D B ε (1/√(smallLevel D ε)) (fitLevel D ε) (ε/(4*D)),
    f.Upper δ τ

theorem fit_available (hd : Detection μ x (clipped x L₁ B) e n r D B ε)
    (hr : 0 < r) (he : 0 < ε) (hb : 0 < B) (hδ : 0 < δ) (ht : 0 < τ)
    (hx : Prior μ x n d b a C)
    (hf : Flat.Good μ x n u u F) (hu : 0 < u)
    (hL : Ranges μ x F L₁ n q)
    (hc : Flat.fourthCost u B b ≤ flatTolerance r D δ τ) :
    Fitting μ x J n r D B ε δ τ := by
  obtain ⟨w,P,h⟩ := hd.regression he
  let f : Fitted μ x J n r D B ε (1/√(smallLevel D ε)) (fitLevel D ε) (ε/(4*D)) :=
    ⟨m,_,e,w,P,hd,h⟩
  refine ⟨f,f.upper_of_flat hr hδ ht ?_⟩
  intro j
  exact (hf.fourth hx hu hb
    (Flat.truncation (hL.small j).sub (hL.small j).proj hb.le _)).trans hc


end Localize

end Residual

end Subthree.Frob
