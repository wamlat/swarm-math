module

public import Overlaps.Plan
public import Overlaps.Extension

/-! Choosing the norm exponent and a fixed strict margin. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cert
open Real Filter Topology Cost

def price (r ξ m a t : ℝ) := r * log (moment a m t ξ)
def unitBound (p r ξ : ℝ) := exp (r * log ((1/p)^(1+ξ)))

structure CostCap (p r ξ τ t bound : ℝ) : Prop where
  cap : ∀ m a : ℝ, p ≤ m → a ≤ 1 → |a-m| ≤ τ → price r ξ m a t ≤ bound

variable {s : Setting} (P : Plan s)

structure Calibration (P : Plan s) where
  ξ : ℝ
  τ : ℝ
  ξp : 0 < ξ
  τp : 0 < τ
  R : ℝ
  R' : ℝ
  B : ℝ
  B' : ℝ
  red1 : CostCap P.p (1/(ξ*s.w)) ξ τ 1 R
  redt : CostCap P.p (1/(ξ*s.w)) ξ τ s.q.tilt R'
  blue1 : CostCap P.z (s.u/(ξ*s.w)) ξ τ 1 B
  bluet : CostCap P.z (s.u/(ξ*s.w)) ξ τ s.q.tilt B'
  gap : exp (psi s.q.height + (R+B'-P.a/s.w)) +
    exp (psi (s.q.tilt*s.q.height) + (R'+B-P.c/s.w)) < 1

namespace Calibration
variable {P}
def r (K : Calibration P) := 1/(K.ξ*s.w)
def b (K : Calibration P) := s.u/(K.ξ*s.w)
def redLimit (K : Calibration P) := exp (psi s.q.height + (K.R+K.B'-P.a/s.w))
def blueLimit (K : Calibration P) := exp (psi (s.q.tilt*s.q.height) + (K.R'+K.B-P.c/s.w))
lemma rp (K : Calibration P) : 0 < K.r := div_pos one_pos (mul_pos K.ξp s.hw)
lemma bn (K : Calibration P) : 0 ≤ K.b := div_nonneg s.hu (mul_pos K.ξp s.hw).le
lemma bzero (K : Calibration P) : K.b = 0 ↔ s.u = 0 := by
  rw [b, div_eq_zero_iff, or_iff_left (mul_pos K.ξp s.hw).ne']
end Calibration

lemma caps {p t ε w u : ℝ} (hp : 0 < p) (hp' : p < 1) (ht : 0 < t) (ht' : t ≤ 1)
    (hε : 0 < ε) (hw : 0 < w) (hu : 0 ≤ u) :
    ∀ᶠ ξ in 𝓝[>] (0:ℝ), ∃ τ : ℝ, 0 < τ ∧ ∀ δ ≤ τ,
      CostCap p (u/(ξ*w)) ξ δ t (u*(entropy p t + ε)/w) := by
  filter_upwards [uniform_cost hp hp'.le ht.le ht' hε,self_mem_nhdsWithin] with ξ h hx
  obtain ⟨τ,hτ,hc⟩ := h
  refine ⟨τ,hτ,fun δ hδ => ⟨?_⟩⟩
  intro m a hm ha he
  have h := mul_le_mul_of_nonneg_left (hc m a hm ha (he.trans hδ)) hu
  unfold price
  rw [show u/(ξ*w)*log (moment a m t ξ) = (u*(log (moment a m t ξ)/ξ))/w by ring]
  exact div_le_div_of_nonneg_right h hw.le

theorem Plan.calibrate : Nonempty (Calibration P) := by
  let a := P.a - (entropy P.p 1 + s.u*entropy P.z s.q.tilt + s.w*(psi s.q.height - log s.r))
  let c := P.c - (entropy P.p s.q.tilt + s.u*entropy P.z 1 +
      s.w*(psi (s.q.tilt*s.q.height) - log (1-s.r)))
  have ha : 0 < a := sub_pos.mpr P.red
  have hc : 0 < c := sub_pos.mpr P.blue
  have h := s.hu
  have hu : 0 < 1+s.u := by linarith
  obtain ⟨ε,hε,hε'⟩ := exists_between (div_pos (lt_min ha hc) hu)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp ((lt_div_iff₀ hu).mp hε')
  unfold a at h1
  unfold c at h2
  have A := caps P.hp P.hp' one_pos le_rfl hε s.hw zero_le_one
  have A' := caps P.hp P.hp' s.q.tilt_pos s.ht hε s.hw zero_le_one
  have B := caps P.hz P.hz' one_pos le_rfl hε s.hw s.hu
  have B' := caps P.hz P.hz' s.q.tilt_pos s.ht hε s.hw s.hu
  obtain ⟨ξ,hξ,⟨a1,ha1,hA⟩,⟨a2,ha2,hA'⟩,⟨b1,hb1,hB⟩,⟨b2,hb2,hB'⟩⟩ :=
    ((show ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y from self_mem_nhdsWithin).and
      (A.and (A'.and (B.and B')))).exists
  let τ := min (min a1 a2) (min b1 b2)
  have hτ : 0 < τ := lt_min (lt_min ha1 ha2) (lt_min hb1 hb2)
  refine ⟨⟨ξ,τ,hξ,hτ,_,_,_,_,hA τ (by unfold τ; simp), hA' τ (by unfold τ; simp),
    hB τ (by unfold τ; simp), hB' τ (by unfold τ; simp), ?_⟩⟩
  have hw := s.hw
  apply lt_of_lt_of_eq _ (show s.r + (1-s.r) = 1 by ring)
  apply add_lt_add
  · rw [← Real.lt_log_iff_exp_lt s.hr]
    field_simp
    linarith only [h1]
  · rw [← Real.lt_log_iff_exp_lt (sub_pos.mpr s.hr')]
    field_simp
    linarith only [h2]

end Overlaps.Cert
