module

public import Overlaps.Maximum

/-! A bounded-total alternative, or a profitable extension of one colour. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cert.Calibration
open Real Finset
variable {V : Type} [Fintype V] [DecidableEq V] {s : Setting} {P : Plan s}
  {K : Calibration P} {C : Colour V} {n : ℕ} {Y Z : Finset V} {a b : Seed V}

namespace Maximal
variable (h : K.Maximal C n Y Z a b) (hn : 0 < n) {v : V} (hv : 0 < h.μ.mass v)

lemma tilted_total {t u z : ℝ} {ht : 0 ≤ t} {ht' : t ≤ 1} {hu : 0 ≤ u} {hu' : u ≤ 1}
    {Y' Z' : Finset V}
    (hstep : K.obj C n Y' Z' (h.tiltA hn hv t ht ht') (h.tiltB hn hv u hu hu') ≤
      K.obj C n Y Z a b * exp (-z)) :
    K.total C n Y' Z' (h.tiltA hn hv t ht ht') (h.tiltB hn hv u hu hu') ≤
      K.total C n Y Z a b * exp
        ((h.armA hn).charge K.ξ t v + (h.armB hn).charge K.ξ u v - z) := by
  rw [← (h.armA hn).change_cost (h.activeA hn hv) ht ht' K.ξ,
      ← (h.armB hn).change_cost (h.activeB hn hv) hu hu' K.ξ]
  exact K.remove_penalty C n Y Z a b hstep

include hv in
lemma red_bound (hstep : ∀ a' b', allowed (C.cut Y true v) K.r a' → allowed Z K.b b' →
      K.obj C n (C.cut Y true v) Z a' b' ≤ K.obj C n Y Z a b * exp (-(P.a/s.w))) :
    h.μ.redSum C.Red (K.gainR (h.armA hn) (h.armB hn) n) v ≤
      exp ((h.armA hn).charge K.ξ 1 v + (h.armB hn).charge K.ξ s.q.tilt v - P.a/s.w) := by
  have hb := hstep _ _ (h.cutA hn hv) (h.keepB hn hv _ s.q.tilt_pos.le s.ht)
  apply weighted_bound h.μ h.pos (K.entry_nn _ _ _ _ _ _) _ (h.tilted_total hn hv hb)
  intro i hi
  split
  · rename_i he
    exact (h.tilt_entry hn hv 1 s.q.tilt zero_le_one le_rfl s.q.tilt_pos.le s.ht hi
      (mem_filter.mpr ⟨(h.live hi).1.1,he⟩) (h.live hi).1.2).le
  · rw [mul_zero]; exact K.entry_nn _ _ _ _ _ _ _

include hv in
lemma blue_bound (hstep : ∀ a' b', allowed Y K.r a' → allowed (C.cut Z false v) K.b b' →
      K.obj C n Y (C.cut Z false v) a' b' ≤ K.obj C n Y Z a b * exp (-(P.c/s.w))) :
    h.μ.blueSum C.Red (K.gainB (h.armA hn) (h.armB hn) n) v ≤
      exp ((h.armA hn).charge K.ξ s.q.tilt v + (h.armB hn).charge K.ξ 1 v - P.c/s.w) := by
  have hb := hstep _ _ (h.keepA hn hv _ s.q.tilt_pos.le s.ht) (h.cutB hn hv)
  apply weighted_bound h.μ h.pos (K.entry_nn _ _ _ _ _ _) _ (h.tilted_total hn hv hb)
  intro i hi
  split
  · rename_i he
    have he' : C.Adj false i v := ⟨he.1,by simpa [Colour.Red] using he.2⟩
    exact (h.tilt_entry hn hv s.q.tilt 1 s.q.tilt_pos.le s.ht zero_le_one le_rfl hi
      (h.live hi).1.1 (mem_filter.mpr ⟨(h.live hi).1.2,he'⟩)).le
  · rw [mul_zero]; exact K.entry_nn _ _ _ _ _ _ _

end Maximal

namespace Scale
variable (D : Scale K)

lemma small (h : K.Maximal C D.n Y Z a b)
    (hR : ∀ v ∈ Y, v ∈ Z → ∀ a' b', allowed (C.cut Y true v) K.r a' → allowed Z K.b b' →
      K.obj C D.n (C.cut Y true v) Z a' b' ≤ K.obj C D.n Y Z a b * exp (-(P.a/s.w)))
    (hB : ∀ v ∈ Y, v ∈ Z → ∀ a' b', allowed Y K.r a' → allowed (C.cut Z false v) K.b b' →
      K.obj C D.n Y (C.cut Z false v) a' b' ≤ K.obj C D.n Y Z a b * exp (-(P.c/s.w))) :
    K.total C D.n Y Z a b ≤ 1/D.δ := by
  have hn := Nat.zero_lt_of_lt D.hn
  by_contra! hbig
  apply D.obstruction h.μ C.Red (h.armA hn) (h.armB hn)
  · exact ⟨h.regularA hn D.hn D.nR,h.regularB hn D.hn D.nB,
      fun v hv => h.red_bound hn hv (hR v (h.live hv).1.1 (h.live hv).1.2),
      fun v hv => h.blue_bound hn hv (hB v (h.live hv).1.1 (h.live hv).1.2)⟩
  · intro i
    apply le_of_mul_le_mul_right _ h.pos
    rw [h.mass,mul_comm D.δ]
    exact (K.entry_le _ _ _ _ _ _ _).trans ((div_lt_iff₀ D.hδ).mp hbig).le

end Scale
end Overlaps.Cert.Calibration
