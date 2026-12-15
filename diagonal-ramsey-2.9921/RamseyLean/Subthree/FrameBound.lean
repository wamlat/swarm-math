import Subthree.FrameLimit

/-! After normalization the contracted sum has a bound tending to zero with the crossing tolerance. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

variable {X : ∀ i, L i → Vec (Bool → I i)} {k : ℕ}

lemma SmallFrame.estimate (h : SmallFrame n X k) (hn : Tendsto n U atTop)
    (p : Bool ⊕ A ≃ Eight) (H : Seq (Slots Bool I)) (V : Seq (Slots A I))
    (hH : Primitive (image H)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in U, ⟪(h.sectionSum hn).val i,(combine p H V).val i⟫^2 ≤
      (((n i:ℝ)⁻¹)^2 * ‖H.val i‖^2 + (k:ℝ) * δ^2) * ‖V.val i‖^2 := by
  classical
  obtain ⟨c,j,hj⟩ := untouched p
  let q := complete j
  filter_upwards [h,h.count hn,h.contracted q H hH hδ] with i hi hc hb
  change ⟪fourthSum _ (X i),box (glue p (I i)) (H.val i) (V.val i)⟫^2 ≤ _
  rw [fourth_split _ _ c,real_inner_smul_left,mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left (hi.1.contract_sum p
    (isolate (Equiv.refl Eight) c) q hj _ _ _) (sq_nonneg _))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans ?_
  rw [mul_add,← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

theorem SmallFrame.orthogonal (h : SmallFrame n X k) (hn : Tendsto n U atTop)
    (p : Bool ⊕ A ≃ Eight) (H : Seq (Slots Bool I)) (V : Seq (Slots A I))
    (hH : Primitive (image H)) :
    ⟪image (h.sectionSum hn),image (combine p H V)⟫ = 0 := by
  have ht : Tendsto (fun i => (n i:ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hn
  have hu : Tendsto (fun δ : ℝ => (k:ℝ)*δ^2*‖image V‖^2) (𝓝[>] 0) (𝓝 0) := by
    have hd : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((hd.pow 2).const_mul (k:ℝ)).mul_const (‖image V‖^2)
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  apply ge_of_tendsto hu
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  have hz := ((ht.inv_tendsto_atTop.pow 2).mul ((image_norm H).pow 2)).add_const ((k:ℝ)*δ^2)
  simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add] using
    le_of_tendsto_of_tendsto ((image_inner (h.sectionSum hn) (combine p H V)).pow 2)
      (hz.mul ((image_norm V).pow 2)) (h.estimate hn p H V hH hδ)

end Tensor
end Subthree.Frob
