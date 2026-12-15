import Subthree.LoebTrajectory

/-! Equality of integrals on individual label pairs determines an integrable function on the type space. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] (μ : ∀ i, Weights (W i))

theorem codes_unique {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} (C : Ramsey.Codes Z)
    {f g : Z → ℝ} (hf : Integrable f ρ) (hg : Integrable g ρ)
    (h : ∀ S ∈ C.sets, (∫ z in S, f z ∂ρ) = ∫ z in S, g z ∂ρ) : f =ᵐ[ρ] g := by
  have hu : (∫ z, f z ∂ρ) = ∫ z, g z ∂ρ := by simpa using h _ C.all
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hf hg
  intro S hs hfinite
  clear hfinite
  induction S, hs using MeasurableSpace.induction_on_inter C.generates
    C.ring.isSetSemiring.isPiSystem with
  | empty => simp
  | basic S hs => exact h S hs
  | compl S hs ih => rw [setIntegral_compl hs hf,setIntegral_compl hs hg,ih,hu]
  | iUnion s hd hs ih =>
    rw [integral_iUnion hs hd hf.integrableOn,integral_iUnion hs hd hg.integrableOn]
    exact tsum_congr ih

theorem atom_unique {μ : ∀ i, Weights (W i)} (hp : Monotone p)
    {f g : Types p → ℝ} (hf : Integrable f (typesLaw μ p)) (hg : Integrable g (typesLaw μ p))
    (h : ∀ n (a b : (p n).Label),
      (∫ x in (path μ hp).atom n a b, f x ∂typesLaw μ p) =
        ∫ x in (path μ hp).atom n a b, g x ∂typesLaw μ p) :
    f =ᵐ[typesLaw μ p] g := by
  apply codes_unique (codes hp) hf hg
  rintro _ ⟨⟨n,S⟩,rfl⟩
  let s : S → Set (Types p) := fun a => read p n ⁻¹' {a.val}
  have he : read p n ⁻¹' S = ⋃ a, s a := by
    ext x
    simp [s]
  have hm (a : S) : MeasurableSet (s a) := (codes hp).meas (cylinder _)
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun x hx hy =>
      hab (Subtype.ext ((show read p n x = a.val from hx).symm.trans hy))
  change (∫ x in read p n ⁻¹' S, f x ∂typesLaw μ p) = ∫ x in read p n ⁻¹' S, g x ∂typesLaw μ p
  rw [he,integral_iUnion hm hd hf.integrableOn,integral_iUnion hm hd hg.integrableOn]
  refine tsum_congr fun a => ?_
  have ha := h n a.val.1 a.val.2
  rw [path_atom] at ha
  exact ha

end Subthree.Frob.Loeb
