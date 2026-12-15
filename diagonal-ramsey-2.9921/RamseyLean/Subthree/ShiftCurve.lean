import Subthree.PrimitiveOrder

/-! A twice integrated form of the third derivative of the translated
objective. It removes the Taylor remainder from the sign analysis. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Turns


structure Curve where
  g : ℝ → ℝ
  d : ℝ → ℝ
  e : ℝ → ℝ
  j : ℝ → ℝ
  first : ∀ w, HasDerivAt g (d w) w
  second : ∀ w, HasDerivAt d (e w) w
  third : ∀ w, HasDerivAt e (j w) w

namespace Curve
variable (p : Curve)

def upper (w : ℝ) := w*p.e w + p.d 0 - p.d w
def lower (w : ℝ) := w*(p.d w + p.d 0) - 2*(p.g w - p.g 0)
def kernel (w : ℝ) := p.lower w / w

lemma cg : Continuous p.g := continuous_iff_continuousAt.mpr (fun w => (p.first w).continuousAt)
lemma cd : Continuous p.d := continuous_iff_continuousAt.mpr (fun w => (p.second w).continuousAt)
lemma ce : Continuous p.e := continuous_iff_continuousAt.mpr (fun w => (p.third w).continuousAt)

def top : Primitive p.upper p.j where
  weight := id
  zero := by simp [upper]
  cont := by have := p.cd; have := p.ce; unfold upper; fun_prop
  pos := fun _ h => h
  deriv := by
    intro w _
    convert ((((hasDerivAt_id' w).fun_mul (p.third w)).add_const (p.d 0)).sub
      (p.second w)) using 1
    · rfl
    · simp

def bottom : Primitive p.lower p.upper where
  weight := fun _ => 1
  zero := by simp [lower]
  cont := by have := p.cg; have := p.cd; unfold lower; fun_prop
  pos := fun _ _ => zero_lt_one
  deriv := by
    intro w _
    convert (((hasDerivAt_id' w).fun_mul ((p.second w).add_const (p.d 0))).sub
      (((p.first w).sub_const (p.g 0)).const_mul 2)) using 1
    · rfl
    · unfold upper; ring

lemma kernel_meas : Measurable p.kernel := p.bottom.cont.measurable.div measurable_id

lemma kernel_ne (hj : ∃ t > 0, p.j t ≠ 0) : ¬ p.kernel =ᵐ[ray] 0 := by
  obtain ⟨t,ht,he⟩ := p.bottom.nonzero (p.top.nonzero hj)
  have hc : ContinuousOn p.kernel (Ioi 0) :=
    p.bottom.cont.continuousOn.div continuousOn_id (fun _ h => (ne_of_gt h))
  intro hz
  have hh := Measure.eqOn_open_of_ae_eq hz isOpen_Ioi hc continuousOn_const ht
  exact div_ne_zero he ht.ne' hh

lemma negative_iff {x y : ℝ} (h : 0 < y) : x/y < 0 ↔ x < 0 := by
  rw [div_lt_iff₀ h,zero_mul]

lemma kernel_order (hs : SignOrder p.j Set.univ) : SignOrder p.kernel (Ioi 0) := by
  have hk := p.bottom.order (p.top.order
    (fun _ _ _ _ _ _ => hs (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)))
  intro x y z hx hy hz he hf ha hb hc
  exact hk hx hy hz he hf ((negative_iff hx).mp ha)
    ((div_pos_iff_of_pos_right hy).mp hb) ((negative_iff hz).mp hc)

lemma kernel_fall (h : Falls p.kernel) : Falls p.j := by
  obtain ⟨u,v,hu,hv,he,hk⟩ := h
  exact p.top.reflect (p.bottom.reflect ⟨u,v,hu,hv,(div_pos_iff_of_pos_right hu).mp he,
    (negative_iff (hu.trans hv)).mp hk⟩)

end Curve

end Turns

end Subthree.Marginal.Extreme
