import Subthree.DisjointRanges

/-! Grow paired orthogonal families and account for the trace of each removal. -/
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

structure Pairs (μ : Weights W) (x : W → Vec I) (y : W → Vec J)
    (F : Matrix I I ℝ) (G : Matrix J J ℝ) (L₁ : Fin m → Matrix I I ℝ)
    (L₂ : Fin m → Matrix J J ℝ) (n C ε : ℝ) : Prop where
  first : Ranges μ x F L₁ n C
  last : Ranges μ y G L₂ n C
  gain : ∀ j, ε < n*triple μ x (projectRows (L₁ j) x) (projectRows (L₂ j) y)

lemma Pairs.prepend_one (hs : Pairs μ x y (F-P) (G-Q) L₁ L₂ n C ε)
    (hf : IsProj F) (hg : IsProj G)
    (hp : SmallRange μ x F P n C) (hq : SmallRange μ y G Q n C)
    (he : ε < n*triple μ x (projectRows P x) (projectRows Q y)) :
    Pairs μ x y F G (prepend P L₁) (prepend Q L₂) n C ε := by
  refine ⟨hs.first.prepend_one hf hp,hs.last.prepend_one hg hq,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simpa only [prepend,Fin.cons_zero] using he
  | succ i => simpa only [prepend,Fin.cons_succ] using hs.gain i

variable [DecidableEq I] [DecidableEq J]

def Available (μ : Weights W) (x : W → Vec I) (y : W → Vec J) (n C ε δ : ℝ) :=
  ∀ P Q, IsProj P → IsProj Q → (1-P).trace ≤ δ*n^2 → (1-Q).trace ≤ δ*n^2 →
    Witness μ x y x P Q n C ε

lemma space_left (hp : SmallRange μ x F P n C)
    (h : (1-F).trace + ((m:ℝ)+1)*(C*n) ≤ δ*n^2) :
    (1-(F-P)).trace + m*(C*n) ≤ δ*n^2 := by
  rw [trace_loss]
  linarith only [hp.tr,h]


end Localize

end Residual

end Subthree.Frob
