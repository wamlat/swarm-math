import Subthree.LowSchedule

/-! Bound the sum of squared singular values at most the cutoff divided by the power, for one block. -/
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

open Quad.Partition Observe
variable [DecidableEq W] {t : W → W} {l : ℕ}

variable {T₀ : Matrix (J × K) I ℝ}

variable {κ ζ : ℝ}

variable [DecidableEq I] [DecidableEq J] {N₀ : ℝ}
variable {f : Fitted μ x J l r D B ε H K₁ ξ}

theorem low_block (hs : LowSchedule H B a C κ ζ M η u N₀)
    (hx : Prior μ x l d b a C) (hc : 0 < C) (hn : N₀ ≤ (l:ℝ))
    (hb : 0 < B) (hk : 0 < κ)
    (hp : Polar μ x l (2*B) (noiseMoments η B) B D u)
    (j : Fin f.m) (s : Spectrum (f.matrix j) 1) :
    sliceMass s (Set.Iic (κ/l)) ≤ (l:ℝ)*ζ := by
  have hl := hx.power
  let T := f.matrix j * sliceProj s (Set.Iic (κ/l))
  have ho : Op T (√(κ/l)) := slice_op s (div_pos hk hl).le fun _ h => h
  obtain ⟨g,hg,hw⟩ := f.regression.image
  have ht : ⟪T,regressor μ l (projectRows g x) (f.v j) (f.e j)⟫ = ‖T‖^2 := by
    rw [← hw]
    exact slice_pair s _
  rw [← slice_mass]
  exact lower_pairing hp hl hs.infoPos hb hk hg (f.detection.first.size j)
    (f.detection.last.size j) (f.detection.first.variance j) (f.detection.last.variance j)
    ho ht (hs.forecast hx hc hn hg) hs.mean hs.error


end Localize

end Residual

end Subthree.Frob
