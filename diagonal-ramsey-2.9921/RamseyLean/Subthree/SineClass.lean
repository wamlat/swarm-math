import Subthree.SignLimit

/-! A dimension independent estimate for the sine pairing, on any
one class of columns. The graph matrix is fixed during the limit. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b c : ℝ}
  {a v : I → ℝ} {m : ℕ}
variable {A : W → I → ℝ} {V₀ : V → I → ℝ}

lemma mean_limit (μ : Weights W) {f : ℕ → W → ℝ} {g : W → ℝ}
    (hf : ∀ i, Tendsto (fun m => f m i) atTop (𝓝 (g i))) :
    Tendsto (fun m => μ.mean (f m)) atTop (𝓝 (μ.mean g)) :=
  tendsto_finsetSum univ (fun i _ => (hf i).const_mul (μ.mass i))

omit [DecidableEq I] in
theorem sine_class (h : ProductBound μ ν L b) (hs : AC σ μ)
    (s : V → Prop) [DecidablePred s] (hc : 0 ≤ c)
    (A : W → I → ℝ) (hv : ∀ y, lengthSq (V₀ y) ≤ 1) :
    ν.mean (fun y => if s y then σ.mean (fun i =>
      L i y * (1 + sin (∑ j, A i j*V₀ y j)/2)) else 0) ≤
        b * (exp (-c) + ν.mean (fun y =>
          if s y then 6 + 2*KL σ μ + 2*σ.mean (fun i => lengthSq (A i)) + 2*c else 0)) := by
  classical
  let P (m : ℕ) (i : W) (y : V) := (law fair (I × Fin m)).mean
    (fun z => tilt (copies m (A i)) z * wave (copies m (V₀ y)) z)
  apply le_of_tendsto (f := fun m => ν.mean (fun y =>
    if s y then σ.mean (fun i => L i y * P m i y) else 0)) (x := atTop)
  · apply mean_limit
    intro y
    by_cases hy : s y
    · simp only [hy,ite_true]
      exact mean_limit σ fun i => (pair_limit (A i) (V₀ y)).const_mul (L i y)
    simp only [hy,ite_false]
    exact tendsto_const_nhds
  filter_upwards [repeated_tilt A,eventually_gt_atTop 0] with m ht hm
  exact h.on_class hs s hc ht
    (fun y z => (repeated_wave hm (hv y) z).1) (fun y z => (repeated_wave hm (hv y) z).2)

end Subthree.Signs
