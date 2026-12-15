import Subthree.WickEmpirical

/-! One law of bounded variances for all limiting moments. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}
variable {I W : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (W i)]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {h : HasMoments μ x}
  {v z : Seq (Slots Bool I)} {M c : ℝ}
open Cells

open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {p : ℕ → Level W} {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]

abbrev Interval (M : ℝ) := ↥(Set.Icc (0:ℝ) (M^2))

def point (hu : Uniform (h.rows Bool) M) (P : Level W) (a d : P.Label) : Interval M :=
  ⟨variance h P a d,variance_nonneg h P a d,variance_le (h := h) hu P a d⟩

def varianceLaw (hu : Uniform (h.rows Bool) M) (P : Level W) : ProbabilityMeasure (Interval M) :=
  pairsLaw (P.law μ) (point (h := h) hu P)

structure Mixing (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i))
    (β : ProbabilityMeasure (Interval M)) : Prop where
  even : ∀ s : ℕ, gramLimit μ x (2*s) =
    (coeff s:ℝ) * ∫ a, a.val ^ s ∂(β : Measure (Interval M))
  odd : ∀ k : ℕ, Odd k → gramLimit μ x k = 0

theorem mixing (hd : Diffuse μ x) (hp : Gaussian h p) (hu : Uniform (h.rows Bool) M) :
    ∃ β : ProbabilityMeasure (Interval M), Mixing μ x β ∧
      Tendsto (fun l => varianceLaw (h := h) hu (p l)) U (𝓝 β) := by
  let v := fun l => varianceLaw (h := h) hu (p l)
  obtain ⟨β,_,hβ⟩ := isCompact_univ.ultrafilter_le_nhds'
    ((hyperfilter ℕ).map v) (Ultrafilter.mem_map.mpr univ_mem)
  rw [Ultrafilter.coe_map] at hβ
  have ht : Tendsto v U (𝓝 β) := hβ
  refine ⟨β,⟨fun s => ?_,fun _ hk => odd_limit hk hd hp⟩,ht⟩
  let f : C(Interval M,ℝ) := ⟨fun a => a.val^s,by fun_prop⟩
  have hc := ProbabilityMeasure.continuous_integral_continuousMap f
  have he := (hc.tendsto β).comp ht
  apply tendsto_nhds_unique ((even_limit s hd hp).mono_left Nat.hyperfilter_le_atTop)
  apply ((he.const_mul (coeff s:ℝ))).congr'
  filter_upwards with l
  simp only [Function.comp_apply,v,varianceLaw,pairs_integral]
  rfl


end Wick

end Subthree.Frob
