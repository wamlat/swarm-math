import Subthree.OneRowBounds

/-! Extract a single pair of positive matrices before cutting small eigenvalues. -/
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

def rowLevel (D K₁ τ M B ξ : ℝ) :=
  τ*K₁^4 / rowRate ξ ((K₁*D)^2*√M) (jointCost K₁ M B)

structure Selected (μ : Weights W) (w : W → Vec I) (y : W → Vec J)
    (A : K → Matrix J I ℝ) (U : Matrix J J ℝ) (n τ r ξ : ℝ) : Prop where
  pos : U.PosSemidef
  op : Op U τ
  tr : U.trace ≤ r*n
  support : ∃ v, (output A v-U).PosSemidef
  gain : n*ξ < ‖pull A U‖^2
  costs : cost μ y U + cost μ w (pull A U) ≤ r^2

theorem SplitBounds.one_pair (h : SplitBounds A n D K₁) (hn : 0 < n)
    (ht : 0 < τ) (hξ : 0 < ξ) (hx : gramMoment μ x 4 ≤ M)
    (hw : gramMoment μ w 4 ≤ B) (hy : gramMoment μ y 4 ≤ B)
    {R : W → Matrix J J ℝ} (hr : ∀ i, Capped (R i) (output A (x i)) τ)
    (hg : n*ξ < μ.mean fun i => ‖pull A (R i)‖^2) :
    ∃ U, Selected μ w y A U n τ (rowLevel D K₁ τ M B ξ) (ξ/2) := by
  have hk := h.pos
  have hle (i : W) : ‖pull A (R i)‖^2 ≤ τ*K₁^4*(output A (x i)).trace :=
    (h.pull_square (hr i).pos (hr i).bound ht.le).trans
      (mul_le_mul_of_nonneg_left (trace_le (hr i).below) (by positivity))
  obtain ⟨i,hi,htr,hc⟩ := select_row hn hξ (show 0 < τ*K₁^4 by positivity) hg
    (h.trace_moment hx) (h.both_costs hx hy hw hr)
    (fun _ => add_nonneg (cost_nonneg _ _ _) (cost_nonneg _ _ _)) hle
  exact ⟨R i,(hr i).pos,(hr i).bound,(trace_le (hr i).below).trans htr,⟨x i,(hr i).below⟩,hi,hc⟩


end Localize

end Residual

end Subthree.Frob
