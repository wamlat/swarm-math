import Subthree.RootedOptimal

/-! Every fixed evaluation can be predicted with arbitrarily small squared error. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells

variable (h : HasMoments μ x) (z : Seq (Cols I))

theorem accurate :
    Tendsto (fun P => second μ x z - variance h P (image z)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let L := 1 + limit fun i => evaluation (μ i) (x i) (z.val i) 4
  have hd : Tendsto (fun δ : ℝ => δ * L) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).mul_const L
  obtain ⟨δ,hb,hδ⟩ := ((hd.eventually (gt_mem_nhds he)).and
    (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin)).exists
  obtain ⟨S,hS,hq⟩ := quantize (show 0 < δ from hδ)
  let _ := hS.fintype
  choose v hv hv' using hq
  let P : Level W :=
    { Label := S
      tag := fun i w => ⟨v ⟪z.val i,x i w⟫,hv _⟩ }
  filter_upwards [eventually_ge_atTop P] with Q hQ
  obtain ⟨t,ht⟩ := (show Q.Finer P from hQ)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr (variance_le h Q z))]
  refine lt_of_le_of_lt (optimal h z Q (fun a => (t a).val) (δ := δ) ?_) hb
  intro i w
  rw [ht]
  exact hv' _

end Subthree.Frob.Tensor.Rooted
