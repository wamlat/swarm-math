import Subthree.LikelihoodTraceContinuity

/-! A continuous coefficient changes by a vanishing amount because both parameter sequences eventually lie in one compact box. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}

lemma ClampLimit.params_mem (h : ClampLimit l L) :
    ∀ᶠ X in l, X.params ∈ boxSet L ∧ X.capped.params ∈ boxSet L := by
  filter_upwards [h.size] with X hx
  exact ⟨in_box hx.1 hx.2,in_box (b := X.capped.v) hx.1 (X.capped_size.trans hx.2)⟩

lemma ClampLimit.coeff_limit (h : ClampLimit l L) {c : Parameters → ℝ} (hc : Continuous c) :
    Tendsto (fun X => c X.params - c X.capped.params) l (𝓝 0) := by
  have hu := (compact_box L).uniformContinuousOn_of_continuous hc.continuousOn
  have hs : Tendsto (fun X => (X.capped.params,X.params)) l (uniformity Parameters) := by
    rw [uniformity_eq_comap_nhds_zero,tendsto_comap_iff]
    exact h.param_limit
  have hp : Tendsto (fun X : Sample => (X.capped.params,X.params)) l
      (𝓟 (boxSet L ×ˢ boxSet L)) :=
    tendsto_principal.mpr (h.params_mem.mono fun _ hx => ⟨hx.2,hx.1⟩)
  have ht : Tendsto (fun X => (c X.capped.params,c X.params)) l (uniformity ℝ) :=
    Tendsto.comp hu (tendsto_inf.mpr ⟨hs,hp⟩)
  rw [uniformity_eq_comap_nhds_zero,tendsto_comap_iff] at ht
  exact ht

end Chaos

end Subthree.Frob.Residual.Retain
