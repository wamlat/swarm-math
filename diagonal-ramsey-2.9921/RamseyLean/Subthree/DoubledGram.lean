import Subthree.TriadGrams

/-! For the required internal cuts it suffices that the first triple is split and the second is met. -/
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

open Coupling Observe
variable {p : A} {U₀ D₀ : Finset (Rest p)} {F : ℕ → ℝ} {X : A → W → Vec I}
  {L₀ τ H₀ : ℝ}

open Localize.Fork (jointKeys joint_whole joint_compl joinInput empty_unique noKeys)
variable {Z : Matrix I (A → I) ℝ} {P Q : Finset A} {R₀ : Finset (A ⊕ A)}
  {Y : A → W → Vec I}

lemma Triple.doubled_gram (h : Triple Z n b τ) (hb : 0 ≤ b) (he : P.disjSum Q = R₀)
    (hp : P.Nonempty) (hr : Pᶜ.Nonempty) (hq : Q.Nonempty) (hs : 2 ≤ R₀ᶜ.card) :
    fourth R₀ (doubled Z) ≤ (b^2*τ)*n := by
  by_cases ht : Qᶜ.Nonempty
  · exact h.split_gram hb he hp hr hq ht
  have he₀ := not_nonempty_iff_eq_empty.mp ht
  rw [← joint_compl he,card_disjSum,he₀,card_empty,add_zero] at hs
  have hv : Subsingleton (Key Qᶜ I) := by rw [he₀]; exact empty_unique
  have hx : Nonempty (Key Qᶜ I) := inferInstance
  rw [fourth,same_fourth _ _ (doubled_cut Z he),mul_assoc]
  exact (intact_gram (triad Z P) (Classical.choice hx) (triad_base Q h.whole) hb).trans
    (mul_le_mul_of_nonneg_left (h.back_gram hp hs) (sq_nonneg _))

end Trim

end Residual

end Subthree.Frob
