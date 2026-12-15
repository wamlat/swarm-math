import Subthree.RecoveryTolerance

/-! Packing gives a single regular array whose normalized feature test controls the whole quadratic component. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Cells
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K W V : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {p q i : ℕ} {n : ℕ → ℕ} {C b ε δ : ℝ}
  {x : ∀ i, W i → Vec (K i)} {Z : Event W → Seq (Cols K)} {L : ℕ → Level W}
variable {D : RowOp W n} {G : Set (Generator W I n)} {E : Projector W} {T : Generator W I n}

theorem packed_test (hd : D.elem ∈ Generator.generated G)
    (hp : ∀ s : Finset ↥G, ∃ A ∈ G, ∀ B ∈ s, A.Extracts B.val)
    (he : 0 < ε) :
    ∃ T ∈ G, ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in U, Adequate T D ε b i := by
  obtain ⟨s,hs⟩ := finite_recovery hd (half_pos he)
  obtain ⟨T,ht,hT⟩ := hp s
  exact ⟨T,ht,tolerance he fun E h => hs E fun B hb => (hT B hb).fix h⟩

lemma accuracy_scale (he : 0 < ε) (C : ℝ) (k : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ δ : ℝ, 0 < δ → δ ≤ b → k * √(16*C^2*C*k*δ) ≤ ε := by
  have ht : Tendsto (fun δ : ℝ => k * √(16*C^2*C*k*δ)) (𝓝 0) (𝓝 0) := by
    have h := (show Continuous fun δ : ℝ => k * √(16*C^2*C*k*δ) by fun_prop).tendsto 0
    simpa using h
  obtain ⟨d,hp,hd⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (gt_mem_nhds he))
  refine ⟨d/2,half_pos hp,fun δ hd' hu => ?_⟩
  apply le_of_lt
  apply hd
  rw [Real.dist_eq,sub_zero,abs_of_pos hd']
  exact hu.trans_lt (half_lt_self hp)

end Subthree.Frob.Residual.Retain
