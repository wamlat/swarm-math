import Subthree.LinearTraceError

/-! On a common support with Frobenius norm O(n), passing to the
Hilbert closure costs arbitrarily little in the normalized trace norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Quad
open Overlaps Tensor

variable {V W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {x y : ∀ i, W i → Vec (I i)}

variable [∀ i, DecidableEq (I i)]

variable {F : Coeff I} {G : Seq (Mats I I)} {P : ∀ i, Mats I I i}

theorem closed_trace (hn : Tendsto n U atTop) {K : ℝ} (hk : 0 ≤ K)
    (hp : P ∈ F.carrier) (hs : ∀ᶠ i in U,
      G.val i * P i = G.val i ∧ Op (P i) 1 ∧ ‖P i‖ ≤ K*(n i:ℝ))
    (h : image G ∈ (traceSpan n F).topologicalClosure) :
    F.Approximates n (fun i => (n i:ℝ) • G.val i) := by
  intro ε he
  have hε := half_pos he
  let δ := ε/2/(K+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨u,hu,hdist⟩ := Metric.mem_closure_iff.mp h δ hd
  obtain ⟨Z,hZ,rfl⟩ := (show u ∈ traceSpan n F from hu)
  change dist (image G) (image Z) < δ at hdist
  obtain ⟨Y,hY,c,hc⟩ := (show Z.val ∈ linearError n F from hZ)
  have ht : Tendsto (fun i => (n i:ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hn
  refine ⟨_,F.times hY hp,?_⟩
  filter_upwards [hs,hc,(image_dist G Z).eventually (ge_mem_nhds hdist),
    ht.eventually (eventually_ge_atTop (c/(ε/2)))] with i hi hu hv hw
  rw [dist_eq_norm] at hv
  apply (compressed_gap _ (Z.val i) _ _ hi.1 hi.2.1 _).trans
  have ha := (mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).mp hw)
    (Nat.cast_nonneg (α := ℝ) (n i)))
  have hb := compression_cost hk (norm_nonneg _) hv (n i)
  have hf := mul_le_mul_of_nonneg_left hi.2.2 (show 0 ≤ (n i:ℝ) * ‖G.val i-Z.val i‖ by positivity)
  linarith only [hf,hb,ha,hu]

end Quad
end Subthree.Frob
