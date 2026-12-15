import Subthree.TraceTests

/-! Every element in the kernel of the projection has a representative
of vanishing trace norm. The closest point in a single operator ball
already gives the required representative. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

theorem trace_representative {v : Space (Mats I J)} (hv : project n v = 0) :
    ∃ x : Seq (Mats I J), image x = v ∧ TraceSmall n x.val := by
  obtain ⟨u,rfl⟩ := representative v
  choose Y hY hy hs ht using fun i =>
    best_approx (u.val i) (by positivity : 0 ≤ 1/(n i:ℝ))
  have hb : Controlled Y := by
    obtain ⟨b,hb⟩ := u.controlled.bound
    exact Controlled.of_bound (C := b) (hb.mono fun i hi => (hy i).trans hi)
  let y := Ultra.Seq.mk Y hb
  have hfix : project n (image y) = image y :=
    project_ops ⟨1,zero_le_one,y,rfl,Eventually.of_forall hY⟩
  have h0 : ⟪image u,image y⟫ = 0 := by
    rw [← hfix,← project_inner,hv,inner_zero_left]
  have hsmall : image y = 0 := by
    have he := le_of_tendsto_of_tendsto ((image_norm y).pow 2) (image_inner u y)
      (Eventually.of_forall hs)
    rw [h0] at he
    exact norm_eq_zero.mp (by nlinarith only [he])
  refine ⟨u-y,?_,?_⟩
  · change image u - image y = image u
    rw [hsmall,sub_zero]
  intro ε he
  filter_upwards [(image_inner u y).eventually (ge_mem_nhds (h0.trans_lt he))] with i hi
  exact fun X hx => (ht i X hx).trans hi

theorem kernel_iff (v : Space (Mats I J)) :
    project n v = 0 ↔ ∃ x : Seq (Mats I J), image x = v ∧ TraceSmall n x.val := by
  refine ⟨trace_representative,?_⟩
  rintro ⟨x,rfl,hx⟩
  exact hx.orthogonal

theorem projection_residual (n : ℕ → ℕ) (v : Space (Mats I J)) :
    ∃ x : Seq (Mats I J), image x = v - project n v ∧ TraceSmall n x.val := by
  apply trace_representative
  rw [map_sub,project_fixed.mpr (show project n v ∈ stable n I J from
    ((stable n I J).orthogonalProjectionOnto v).property),sub_self]

end Subthree.Frob
