import Subthree.InternalRetention

/-! The change in the moment pairing is charged to one tolerance at a singleton and the other at an internal cut. -/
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

lemma one_loss (hs : S ∈ targets A) :
    |⟪z-y,m⟫| ≤ scale j (δ+ε)*(H₀*n) := by
  have ha := h.size.trans_le h.cutoff
  have hn := h.power
  have hd := h.first
  have he := h.rest
  by_cases hi : 2 ≤ S.card
  · apply (abs_pair _ _).trans
    have hh : scale j ε ≤ scale j (δ+ε) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd) (by positivity)
    have hc := (internal_change h hz hy hs hi).trans
      (mul_le_mul_of_nonneg_right hh hn.le)
    exact (mul_le_mul hc h.moment (norm_nonneg _) ((norm_nonneg _).trans hc)).trans_eq (by ring)
  have hl := card_pos.mpr (target_iff.mp hs).1
  have hs' : S.card = 1 := by omega
  have ht : ‖z‖ ≤ a*(H₀*n/a) := hz.length.trans_eq (mul_div_cancel₀ _ ha.ne').symm
  have hv : δ ≤ scale j (δ+ε) := (le_add_of_nonneg_right he).trans
    (le_mul_of_one_le_left (add_nonneg hd he) (one_le_pow₀ (by norm_num)))
  apply (hy.transfer ha ht (h.singleton S hs hs')).trans
  rw [mul_comm]
  exact mul_le_mul hv hz.length (norm_nonneg _) (hd.trans hv)

lemma next_loss (hs : S ∈ targets A) :
    |⟪x-y,m⟫| ≤ scale (j+1) (δ+ε)*(H₀*n) := by
  rw [scale_succ,add_mul]
  exact (split_pair _ z _ _).trans (add_le_add hz.loss (one_loss h hz hy hs))

end Trim

end Residual

end Subthree.Frob
