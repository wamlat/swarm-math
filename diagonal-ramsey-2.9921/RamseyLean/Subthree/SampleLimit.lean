import Subthree.SampleRates

/-! A match kernel with a short second list is orthogonal in the limit to bounded tests of vanishing four-cycle average. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Samples
variable {V : ℕ → Type} [∀ i, Fintype (V i)] {S : Lists V L n}
  {T : ∀ i, W i → V i → ℝ} {B : ℝ}

def shortLength (S : Lists V L n) :=
  ∃ b : ℕ → ℝ, Rates.Slow b ∧
    ∀ᶠ i in U, (S.μ i).mean (fun y => squareLength (S.f i y)) ≤ b (n i)

theorem vanishing_pair (hn : Tendsto n U atTop) (hs : S.shortLength)
    (hB : 0 ≤ B) (hb : ∀ᶠ i in U, ∀ x y, |T i x y| ≤ B)
    (ht : Tendsto (fun i => box (R.μ i) (S.μ i) (T i)) U (𝓝 0)) :
    Tendsto (fun i => dot (R.μ i) (S.μ i) (R.f i) (S.f i) (T i)) U (𝓝 0) := by
  obtain ⟨b,hb',hl⟩ := hs
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨t,hc,ht'⟩ := (((bill_limit R.k S.k R.C S.C B).eventually
    (gt_mem_nhds he)).and (eventually_gt_atTop 0)).exists
  have hr := (length_rate S.k S.C hb' ht').comp hn
  have h := ((continuous_bill R.k S.k t R.C S.C B).tendsto _).comp (ht.prodMk_nhds hr)
  filter_upwards [h.eventually (gt_mem_nhds hc),hl,hb,R.valid,S.valid] with i hi hi' hT hf hv
  have hp := hf.power
  rw [Real.dist_eq,sub_zero]
  exact (Samples.bound hf hv hi' hT hB ht'
    (by positivity : 0 < (n i:ℝ)^((t:ℝ)⁻¹)) (cutoff_power _ ht')).trans_lt hi

end Subthree.Frob.Lists
