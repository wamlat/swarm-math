import Subthree.TrimData

/-! Every singleton step preserves the internal tests. Every internal step at worst doubles the tolerance. -/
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

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)

open Slots
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty I]
  {S T B C₀ D E : Finset A} {z y : Vec (A → I)}
  {d q t ε δ : ℝ}

variable {m x : Vec (A → I)} {H₀ ξ τ : ℝ}

variable {R₀ : Finset (Finset A)} {j : ℕ}

variable (h : Ready x m n H₀ a δ ε) (hz : Stage x m z n H₀ a δ ε R₀ j)
  (hy : Deletion S z y a)

include h hz hy

lemma internal_change (hs : S ∈ targets A) (hl : 2 ≤ S.card) :
    ‖z-y‖ ≤ scale j ε*n :=
  hy.cost (h.size.trans_le h.cutoff)
    (hz.length.trans (mul_le_mul_of_nonneg_right h.cutoff h.power.le)) (hz.small S hs hl)

lemma next_small (hs : S ∈ targets A) (ht : T ∈ targets A) (hu : 2 ≤ T.card) :
    Small T y n (scale (j+1) ε*n) := by
  have hs' : Small T z n (scale j ε*n) := hz.small T ht hu
  rw [scale_succ,add_mul]
  intro K _ X ho hn
  by_cases hc : Compatible S T
  · have hr : Small T y n (scale j ε*n) := by
      intro _ _ L hl hq
      rcases hy.action hc with hh|hh
      · exact hs'.act hh L hl hq
      exact hs'.other hh L hl hq
    exact (hr X ho hn).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by positivity) h.rest) h.power.le))
  obtain ⟨hl,hk⟩ := smaller_difference hc
  have hh := Finset.card_pos.mpr hl
  exact hs'.change (internal_change h hz hy hs (by omega)) X ho hn

end Trim

end Residual

end Subthree.Frob
