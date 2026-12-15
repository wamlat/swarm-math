import Subthree.CutUpdate

/-! Measure the norm retained by a test in a given Frobenius norm budget. Compatible deletions preserve this bound. -/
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

def Small (S : Finset A) (z : Vec (A → I)) (r ε : ℝ) :=
  ∀ {J : Type} [Fintype J] (X : Matrix J (Key S I) ℝ), Op X 1 → ‖X‖ ≤ r →
    ‖X*cut S z‖ ≤ ε

lemma Small.act (hz : Small S z r ε) (h : Acts S z y) : Small S y r ε := by
  obtain ⟨P,hp,he⟩ := h
  intro J _ X hx hn
  rw [he,← Matrix.mul_assoc]
  exact hz _ (Op.compose_one hx hp) ((Op.right hp zero_le_one X).trans
    (by rw [one_mul]; exact hn))

lemma Small.other (hz : Small S z r ε) (h : Acts Sᶜ z y) : Small S y r ε := by
  obtain ⟨P,hp,he⟩ := opposite_iff.mp h
  intro J _ X hx hn
  rw [he,← Matrix.mul_assoc]
  exact (Op.right hp zero_le_one _).trans (by rw [one_mul]; exact hz X hx hn)

lemma Small.mono (hz : Small S z r ε) (he : ε ≤ δ) : Small S z r δ :=
  fun X hx hn => (hz X hx hn).trans he

lemma Small.change (hz : Small S z r ε) (he : ‖z-y‖ ≤ δ) : Small S y r (ε+δ) := by
  intro J _ X hx hn
  have hh : ‖X*cut S (z-y)‖ ≤ δ := (hx _).trans (by rwa [one_mul,cut_size])
  have hu : X*cut S y = X*cut S z - X*cut S (z-y) := by
    change _ = X*cut S z - X*(cut S z - cut S y)
    rw [Matrix.mul_sub,sub_sub_cancel]
  rw [hu]
  exact (norm_sub_le _ _).trans (add_le_add (hz X hx hn) hh)

end Trim

end Residual

end Subthree.Frob
