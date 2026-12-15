import Subthree.ThirdWitness

/-! A large section with controlled Gram moments suffices in either orientation. -/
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

def Large (μ : Weights W) (A : K → Matrix J I ℝ) (n M ξ : ℝ) :=
  ∃ v : W → Vec I, gramMoment μ v 4 ≤ M ∧ gramMoment μ v 6 ≤ M ∧
    n*ξ < strength μ A v

def Alternative (μ : Weights W) (x : W → Vec I) (y : W → Vec J) (n M ξ : ℝ) :=
  Large μ (family μ n x y x) n M ξ ∨ Large μ (family μ n y x x) n M ξ

lemma Large.projections (hA : Large μ A n M ξ)
    (hs : Schedule D K₁ M B ξ C ε) (h : SplitBounds A n D K₁)
    (hf : Confined A F G) (hn : 0 < n) (hd : 0 < D) (hm : 0 < M) (hξ : 0 < ξ)
    (hw : gramMoment μ w 4 ≤ B) (hy : gramMoment μ y 4 ≤ B) :
    Wins μ w y A F G n C ε := by
  obtain ⟨v,h₄,h₆,ha⟩ := hA
  exact two_projections hs h hf hn hd hm hξ h₄ h₆ hw hy ha

theorem witness_of_large (hf : IsProj F) (hg : IsProj G)
    (hp : Prepared μ (projectRows F x) (projectRows G y) n D η K₁)
    (ha : Alternative μ (projectRows F x) (projectRows G y) n M ξ)
    (hs : Schedule D K₁ M B ξ C ε) (hm : 0 < M) (hξ : 0 < ξ)
    (hx : gramMoment μ x 4 ≤ B) (hy : gramMoment μ y 4 ≤ B) :
    Witness μ x y x F G n C ε := by
  have hn := hp.first.power
  have hd := hp.first.pos
  rcases ha with h|h
  · exact Wins.witness hn hf hg hf (h.projections hs hp.first_family
      (confined_tensor hf hg _ _ _ _ _) hn hd hm hξ hx hy)
  exact Witness.flip (Wins.witness hn hg hf hf (h.projections hs hp.last_family
    (confined_tensor hg hf _ _ _ _ _) hn hd hm hξ hy hx))


end Localize

end Residual

end Subthree.Frob
