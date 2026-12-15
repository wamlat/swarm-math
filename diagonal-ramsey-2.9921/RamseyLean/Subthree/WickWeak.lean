import Subthree.WickApproximation

/-! A sequential moment criterion also works along the chosen ultrafilter. -/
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

variable {ρ : ProbabilityMeasure ℝ} {a : ℕ → ℝ}

theorem Determines.filter (hd : Determines a ρ) {ι : Type} {l : Filter ι}
    {ν : ι → ProbabilityMeasure ℝ}
    (hv : ∀ i (k : ℕ), MemLp id k (ν i : Measure ℝ))
    (hm : ∀ k, Tendsto (fun i => raw (ν i : Measure ℝ) k) l (𝓝 (a k))) :
    Tendsto ν l (𝓝 ρ) := by
  by_contra hn
  obtain ⟨s,hs,hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  let f := fun i => raw (ν i : Measure ℝ)
  have hf : Tendsto f l (𝓝 a) := tendsto_pi_nhds.mpr hm
  have hc : a ∈ closure (f '' {i | ν i ∉ s}) := by
    apply mem_closure_iff_nhds.mpr
    intro v hv'
    obtain ⟨i,hi,hi'⟩ := (hbad.and_eventually (hf.eventually hv')).exists
    exact ⟨f i,hi',i,hi,rfl⟩
  obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.mp hc
  choose i hi hei using hy
  have he : Tendsto (fun n => f (i n)) atTop (𝓝 a) := ht.congr fun n => (hei n).symm
  have hh : Tendsto (fun n => ν (i n)) atTop (𝓝 ρ) :=
    hd.weak (fun n => hv (i n)) (tendsto_pi_nhds.mp he)
  obtain ⟨n,hn'⟩ := (hh.eventually hs).exists
  exact hi n hn'

def entryLaw (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i)) (i : ℕ) :=
  pairsLaw (μ i) (Tensor.kernel (x i))

include h in
theorem Determines.entry (hd : Determines (gramLimit μ x) ρ) :
    Tendsto (entryLaw μ x) U (𝓝 ρ) := by
  refine hd.filter (fun i k => empirical_lp _ _ _) fun k => ?_
  simp only [entryLaw,empirical_raw]
  exact gram_converges (h := h) k


end Wick

end Subthree.Frob
