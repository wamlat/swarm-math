import Subthree.RunPairOrthogonal

/-! A diffuse factor gives zero fibre mean without any restriction on the nested label sequence. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}
open ProbabilityTheory
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {f g : Ω → ℝ}
open scoped RealInnerProductSpace
variable {I : ℕ → Type} [∀ i, Fintype (I i)] {J K : Type}
  {X Z : Side μ I J} {X' Z' : Side μ I K} {H : J → Ω → ℝ} {H' : K → Ω → ℝ}

open Tensor

theorem Reads.mean_zero (hp : Monotone p) (h : Reads X Z Y H) (j : J)
    (hd : Diffuse μ (component X.X j)) :
    ∀ᵐ u ∂typesLaw μ p, Integrable (H j) (kernel μ p Y u) ∧
      (∫ ω, H j ω ∂kernel μ p Y u) = 0 := by
  let s := fun _ : Unit => j
  have he : monomial H s = H j := by funext ω; simp [monomial,s]
  rw [← he]
  apply rect_zero hp h.1 (h.monomial_meas s) (h.product s) (entries_square _ _)
  intro E F
  have hv : (X.take s).mass E = 0 :=
    hd.mass_zero (X.moments j) Fintype.card_unit (Cells.indicator E)
  have ht := actual_lim (X.take s) (Z.take s) E F
  rw [hv,inner_zero_left] at ht
  exact ht.congr' (Eventually.of_forall fun i => (entries_mask _ _ E F i).symm)

theorem Reads.mixed_int (p : ℕ → Level W) (h : Reads X Z Y H)
    (h' : Reads X' Z' Y H') (j : J) (k : K) :
    ∀ᵐ u ∂typesLaw μ p, Integrable (fun ω => H j ω * H' k ω) (kernel μ p Y u) := by
  have hm : Measurable (fun ω => H j ω * H' k ω) := (h.2 j).1.mul (h'.2 k).1
  exact (conditional_int p h.1 hm
    ((h.mixed h' j k).integrable (mixed_square X Z X' Z' j k).first.choose_spec)).2

end Subthree.Frob.Loeb
