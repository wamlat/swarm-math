import Subthree.RunProjectedRectangle

/-! Nonnegative integrals on all finite label pairs give nonnegativity almost everywhere on the type space. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor Tensor.Rooted
variable {p : ℕ → Level W} {P : Level W} {n m : ℕ}

lemma finite_positive_integral {Z : Type} [MeasurableSpace Z] {ρ : Measure Z}
    {f : Z → ℝ} (hi : Integrable f ρ) : (∫⁻ z, ENNReal.ofReal (f z) ∂ρ) ≠ ⊤ :=
  ((lintegral_ofReal_le_lintegral_enorm f).trans_lt hi.hasFiniteIntegral).ne

theorem codes_nonneg {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
    (C : Ramsey.Codes Z) {f : Z → ℝ} (hm : Measurable f) (hi : Integrable f ρ)
    (h : ∀ S ∈ C.sets, 0 ≤ ∫ z in S, f z ∂ρ) : ∀ᵐ z ∂ρ, 0 ≤ f z := by
  have hl := C.localize ρ _ _ hm.neg.ennreal_ofReal (finite_positive_integral hi.neg)
    (finite_positive_integral hi) (by
      intro S hs
      have he := h S hs
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi.integrableOn,sub_nonneg] at he
      exact (ENNReal.toReal_le_toReal (finite_positive_integral hi.neg.integrableOn)
        (finite_positive_integral hi.integrableOn)).mp he)
  filter_upwards [hl] with z hz
  by_contra! hn
  have he : ENNReal.ofReal (-f z) ≤ ENNReal.ofReal (f z) := hz
  rw [ENNReal.ofReal_of_nonpos hn.le,nonpos_iff_eq_zero] at he
  exact (ENNReal.ofReal_pos.mpr (neg_pos.mpr hn)).ne' he

theorem atoms_nonneg [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
    (hp : Monotone p) {f : Types p → ℝ} (hm : Measurable f) (hi : Integrable f (typesLaw μ p))
    (h : ∀ n (a b : (p n).Label), 0 ≤ ∫ x in (path μ hp).atom n a b, f x ∂typesLaw μ p) :
    ∀ᵐ z ∂typesLaw μ p, 0 ≤ f z := by
  apply codes_nonneg (codes hp) hm hi
  rintro _ ⟨⟨n,S⟩,rfl⟩
  let s : S → Set (Types p) := fun a => read p n ⁻¹' {a.val}
  have he : read p n ⁻¹' S = ⋃ a, s a := by
    ext x
    simp [s]
  have ha (a : S) : MeasurableSet (s a) := (codes hp).meas (cylinder _)
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro a b hab
    exact Disjoint.preimage _ (Set.disjoint_singleton.mpr (fun h => hab (Subtype.ext h)))
  change 0 ≤ ∫ x in read p n ⁻¹' S, f x ∂typesLaw μ p
  rw [he,integral_iUnion ha hd hi.integrableOn]
  refine tsum_nonneg fun a => ?_
  have hc := h n a.val.1 a.val.2
  rw [path_atom] at hc
  exact hc

end Subthree.Frob.Loeb
