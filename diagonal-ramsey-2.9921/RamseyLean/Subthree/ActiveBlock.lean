import Subthree.BoundaryDeficit

/-! Reindex a subset of active coordinates. A rule on the subset
has zero correlation with every discarded coordinate. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame
namespace Box
variable {m n : ℕ} {d t : ℝ}

abbrev TestRule (m : ℕ) := Rule (Fin m → ℝ)

def embed (s : Finset (Fin n)) (i : Fin s.card) := (s.equivFin.symm i).val

lemma embed_inj (s : Finset (Fin n)) : Function.Injective (embed s) :=
  Subtype.val_injective.comp s.equivFin.symm.injective

def pad (s : Finset (Fin n)) (a : Fin s.card → ℝ) (j : Fin n) :=
  if h : j ∈ s then a (s.equivFin ⟨j,h⟩) else 0

lemma pad_embed (s : Finset (Fin n)) (a : Fin s.card → ℝ) (i : Fin s.card) :
    pad s a (embed s i) = a i := by
  simp [pad,embed,(s.equivFin.symm i).property]

lemma pad_pos (s : Finset (Fin n)) {a : Fin s.card → ℝ} (h : ∀ i, 0 ≤ a i)
    (j : Fin n) : 0 ≤ pad s a j := by
  unfold pad
  split
  · exact h _
  exact le_rfl

lemma sum_active (s : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ j ∈ s, f j = ∑ i, f (embed s i) := by
  rw [← Finset.sum_coe_sort s]
  exact (Equiv.sum_comp s.equivFin.symm fun j => f j.val).symm

lemma sum_total (s : Finset (Fin n)) (f : Fin n → ℝ) (hf : ∀ i, i ∉ s → f i = 0) :
    ∑ i, f i = ∑ i, f (embed s i) :=
  (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hf i hi)).symm.trans
    (sum_active s f)

lemma dual_active (s : Finset (Fin n)) (t : ℝ) (z a : Fin s.card → ℝ) :
    dual t (pad s z) (pad s a) = dual t z a := by
  unfold dual
  rw [sum_total s _ (by intro i hi; simp [pad,hi,offer])]
  simp only [pad_embed]

lemma dual_take (s : Finset (Fin n)) (t : ℝ) (y a : Fin n → ℝ)
    (ha : ∀ i, i ∉ s → a i = 0) :
    dual t y a = dual t (take s y) (take s a) := by
  unfold dual
  rw [sum_total s _ (by intro i hi; simp [ha i hi,offer])]
  rfl

def pick (d : ℝ) (r : TestRule m) (i : Fin m) :=
  (∫ x, (1-(x i)^2)*r.K x ∂stdLaw (Fin m))/d

namespace Active
variable (s : Finset (Fin n)) (G : Frame n) (r : TestRule s.card)

def H (w : G.Ω) := r.K (G.block (embed s) w)

lemma meas : Measurable (H s G r) := r.meas.comp (G.block_measurable _)

lemma finite : Integrable (H s G r) G.μ := by
  refine Integrable.of_bound (meas s G r).aestronglyMeasurable 1 (ae_of_all _ fun w => ?_)
  rw [H,Real.norm_eq_abs,abs_of_nonneg (r.bound _).1]
  exact (r.bound _).2

lemma mul_U (i : Fin n) : Integrable (fun w => H s G r w * G.U i w) G.μ :=
  r.finite_mul (G.block_measurable _) ((G.lp_U i).integrable (by norm_num))

lemma mul_Z : Integrable (fun w => H s G r w * G.Z w) G.μ :=
  r.finite_mul (G.block_measurable _) (G.lp_Z.integrable (by norm_num))

lemma mass : (∫ w, H s G r w ∂G.μ) = ∫ x, r.K x ∂stdLaw (Fin s.card) := by
  rw [← G.block_law (embed_inj s),
    integral_map (G.block_measurable _).aemeasurable r.meas.aestronglyMeasurable]
  rfl

lemma linear : (∫ w, H s G r w * G.Z w ∂G.μ) = 0 := by
  let f := fun x : Fin n → ℝ => take s x
  have hf : Measurable f := Measurable.of_eval (fun _ => measurable_pi_apply _)
  have hi : IndepFun (H s G r) G.Z G.μ := G.separate.comp (r.meas.comp hf) measurable_id
  rw [hi.integral_fun_mul_eq_mul_integral (meas s G r).aestronglyMeasurable
    G.measZ.aestronglyMeasurable,G.mean_Z,mul_zero]

lemma outside {i : Fin n} (h : i ∉ s) : (∫ w, H s G r w * G.U i w ∂G.μ) = 0 := by
  have he : ∀ j (_ : Unit), embed s j ≠ i :=
    fun j _ hj => h (hj ▸ (show embed s j ∈ s from (s.equivFin.symm j).property))
  let f := fun x : Unit → ℝ => 1-(x ())^2
  have hf : Measurable f := by unfold f; fun_prop
  have hi : IndepFun (H s G r) (G.U i) G.μ :=
    (split_coordinates G.independent G.measW (embed s) (fun _ : Unit => i) he).comp r.meas hf
  rw [hi.integral_fun_mul_eq_mul_integral (meas s G r).aestronglyMeasurable
    (hf.comp (G.block_measurable (fun _ : Unit => i))).aestronglyMeasurable,G.mean_U,mul_zero]

lemma coordinate (hd : 0 < d) (i : Fin n) :
    (∫ w, H s G r w * G.U i w ∂G.μ) = d*pad s (pick d r) i := by
  by_cases h : i ∈ s
  · let j := s.equivFin ⟨i,h⟩
    have he : embed s j = i := by simp [j,embed]
    let f := fun x : Fin s.card → ℝ => (1-(x j)^2)*r.K x
    have hf : Measurable f := (measurable_const.sub ((measurable_pi_apply j).pow_const 2)).mul r.meas
    rw [pad,dite_eq_left h]
    change _ = d * ((∫ x, f x ∂stdLaw (Fin s.card))/d)
    rw [mul_div_cancel₀ _ hd.ne',← G.block_law (embed_inj s),
      integral_map (G.block_measurable _).aemeasurable hf.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with w
    simp only [f,H,Frame.block,he,Frame.U,mul_comm]
  simp [outside s G r h,pad,h]

end Active
end Box
end Subthree.Regular
