import Subthree.RangePairs

/-! Iterate the witness theorem under the remaining dimension budget. -/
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

variable [DecidableEq I] [DecidableEq J]

theorem Available.pack (ha : Available μ x y n C ε δ)
    (hn : 0 < n) (hc : 0 < C) (m : ℕ)
    (hf : IsProj F) (hg : IsProj G)
    (hl : (1-F).trace + m*(C*n) ≤ δ*n^2) (hr : (1-G).trace + m*(C*n) ≤ δ*n^2) :
    ∃ (L₁ : Fin m → Matrix I I ℝ) (L₂ : Fin m → Matrix J J ℝ),
      Pairs μ x y F G L₁ L₂ n C ε := by
  induction m generalizing F G with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,⟨fun i => i.elim0,fun i => i.elim0⟩,
      ⟨fun i => i.elim0,fun i => i.elim0⟩,fun i => i.elim0⟩
  | succ m ih =>
    rw [Nat.cast_succ] at hl hr
    have he : 0 ≤ ((m:ℝ)+1)*(C*n) := by positivity
    obtain ⟨P,Q,hp,hq,hs⟩ := ha F G hf hg
      ((le_add_of_nonneg_right he).trans hl) ((le_add_of_nonneg_right he).trans hr)
    obtain ⟨L₁,L₂,h⟩ := ih (difference_proj hf hp.proj hp.sub)
      (difference_proj hg hq.proj hq.sub) (space_left hp hl) (space_left hq hr)
    exact ⟨_,_,h.prepend_one hf hg hp hq hs⟩


end Localize

end Residual

end Subthree.Frob
