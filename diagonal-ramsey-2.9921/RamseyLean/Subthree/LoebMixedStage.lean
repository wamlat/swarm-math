import Subthree.LoebMixedGrowth

/-! On almost every fibre, all mixed cumulants with at least three Gaussian slots vanish at a prepared stage. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}
open ProbabilityTheory
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {f : Ω → ℝ} {g : Types p → ℝ}
variable {I L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (L i)] {J K : Type}
  {X Z : Side μ I J} {C D : Side μ L K} {H : J → Ω → ℝ} {T : K → Ω → ℝ}
variable {Ω' : Type} [MeasurableSpace Ω'] [StandardBorelSpace Ω'] [Nonempty Ω']
  {Y' : Point (Pair W) → Ω'} {pr : Ω' → Ω}

theorem Prepared.thin [Countable J] [Countable K] (hp : Monotone p)
    (ht : Prepared (joinSide C X) (joinSide D Z) p)
    (h : Reads C D Y T) (h' : Reads X Z Y H)
    (hc : ∀ k, Growth μ (component C.X k) 2)
    (hx : ∀ j, Growth μ (component X.X j) 1) :
    ∀ᵐ z ∂typesLaw μ p, Bias.Thin (kernel μ p Y z) (Sum.elim T H) Bias.kind :=
  (ht.good hp (h.join h')).mono fun _ hz => hz.thin hc hx

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Ω'] [Nonempty Ω'] in
lemma Reads.extend (h : Reads X Z Y H) (hy : AEMeasurable Y' (pairLaw μ))
    (hm : Measurable pr) (he : ∀ x, pr (Y' x) = Y x) :
    Reads X Z Y' (fun j => H j ∘ pr) :=
  ⟨hy,fun j => ⟨(h.2 j).1.comp hm,by simp only [Function.comp_def,he]; exact (h.2 j).2⟩⟩

theorem kernel_project (p : ℕ → Level W) (hy : AEMeasurable Y' (pairLaw μ))
    (hm : Measurable pr) (he : ∀ x, pr (Y' x) = Y x) :
    ∀ᵐ z ∂typesLaw μ p, kernel μ p Y z = (kernel μ p Y' z).map pr := by
  rw [← show pr ∘ Y' = Y from funext he]
  filter_upwards [condDistrib_comp (project_meas p).aemeasurable hy hm] with z hz
  exact hz.trans (Kernel.map_apply _ hm _)

end Subthree.Frob.Loeb
