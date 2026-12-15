module

public import Overlaps.Objective

/-! A maximum at fixed neighbourhoods is stationary in each coordinate. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cert.Calibration.Maximal
open Real Finset
variable {V : Type} [Fintype V] [DecidableEq V] {s : Setting} {P : Plan s}
  {K : Calibration P} {C : Colour V} {n : ℕ} {Y Z : Finset V} {a b : Seed V}
  (h : K.Maximal C n Y Z a b) (hn : 0 < n)

lemma regularA (hn' : 1 < n) (hsize : 2*K.r*(1+K.ξ) ≤ n) :
    (h.armA hn).Regular h.μ n K.ξ := by
  let c := fun i => if i ∈ Y ∧ i ∈ Z then (K.blueF C).row n b i else 0
  have he (x : Seed V) (i : V) :
      c i * factor P.p (h.armA hn).H n x.1 x.2.val i = K.entry C n Y Z x b i := by
    by_cases hi : i ∈ Y ∧ i ∈ Z
    · simp only [entry,c,hi]
      exact mul_comm _ _
    · simp [entry,c,hi]
  apply Arm.Stationary.regular (c := c) _ h.pos hn' K.ξp hsize
  constructor
  · intro i
    unfold c
    split
    · exact Feature.row_nn _ _ _ _
    · exact le_rfl
  · intro i; exact (h.mass i).trans (he a i).symm
  · intro ν' hs β hβ
    let x : Seed V := (ν',⟨β,hβ⟩)
    have ha : allowed Y K.r x := fun hr i hi => hs i (h.left hr i hi)
    have ht := h.top' x b ha h.right
    rw [sub_self, add_zero] at ht
    exact (sum_congr rfl (fun i _ => he x i)).trans_le ht

lemma regularB (hn' : 1 < n) (hsize : 2*K.b*(1+K.ξ) ≤ n) :
    (h.armB hn).Regular h.μ n K.ξ := by
  let c := fun i => if i ∈ Y ∧ i ∈ Z then (K.redF C).row n a i else 0
  have he (x : Seed V) (i : V) :
      c i * factor P.z (h.armB hn).H n x.1 x.2.val i = K.entry C n Y Z a x i := by
    by_cases hi : i ∈ Y ∧ i ∈ Z
    · simp only [entry,c,hi]
      rfl
    · simp [entry,c,hi]
  apply Arm.Stationary.regular (c := c) _ h.pos hn' K.ξp hsize
  constructor
  · intro i
    unfold c
    split
    · exact Feature.row_nn _ _ _ _
    · exact le_rfl
  · intro i; exact (h.mass i).trans (he b i).symm
  · intro ν' hs β hβ
    let x : Seed V := (ν',⟨β,hβ⟩)
    have hb : allowed Z K.b x := fun hr i hi => hs i (h.right hr i hi)
    have ht := h.top' a x h.left hb
    rw [sub_self, zero_add] at ht
    exact (sum_congr rfl (fun i _ => he x i)).trans_le ht

variable {v : V} (hv : 0 < h.μ.mass v)

lemma activeA (hv : 0 < h.μ.mass v) : 0 < (h.armA hn).Δ v :=
  ((K.redF C).row_pos hn (h.live hv).2.1).2.2
lemma activeB (hv : 0 < h.μ.mass v) : 0 < (h.armB hn).Δ v :=
  ((K.blueF C).row_pos hn (h.live hv).2.2).2.2

def tiltA (hv : 0 < h.μ.mass v) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Seed V :=
  ((h.armA hn).tilted v (h.activeA hn hv) t h0 h1,a.2)

def tiltB (hv : 0 < h.μ.mass v) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Seed V :=
  ((h.armB hn).tilted v (h.activeB hn hv) t h0 h1,b.2)

lemma keepA (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    allowed Y K.r (h.tiltA hn hv t h0 h1) := fun hr y hy =>
  (h.armA hn).tilted_support (h.activeA hn hv) h0 h1 y (h.left hr y hy)

lemma keepB (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    allowed Z K.b (h.tiltB hn hv t h0 h1) := fun hr y hy =>
  (h.armB hn).tilted_support (h.activeB hn hv) h0 h1 y (h.right hr y hy)

lemma cutA :
    allowed (C.cut Y true v) K.r (h.tiltA hn hv 1 zero_le_one le_rfl) := by
  intro hr y hy
  by_cases hmem : y ∈ Y
  · have ha : ¬ C.Adj true v y := fun h' => hy (mem_filter.mpr ⟨hmem,(C.comm _ _ _).mp h'⟩)
    apply (h.armA hn).tilted_one (h.activeA hn hv)
    change (K.redF C).H v y = 0
    simp [redF,colourFeature,hr.ne',ha]
  exact h.keepA hn hv 1 zero_le_one le_rfl hr y hmem

lemma cutB :
    allowed (C.cut Z false v) K.b (h.tiltB hn hv 1 zero_le_one le_rfl) := by
  intro hr y hy
  by_cases hmem : y ∈ Z
  · have ha : ¬ C.Adj false v y := fun h' => hy (mem_filter.mpr ⟨hmem,(C.comm _ _ _).mp h'⟩)
    apply (h.armB hn).tilted_one (h.activeB hn hv)
    change (K.blueF C).H v y = 0
    simp [blueF,colourFeature,hr.ne',ha]
  exact h.keepB hn hv 1 zero_le_one le_rfl hr y hmem

lemma tilt_entry (t u : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {i : V} (hi : 0 < h.μ.mass i) {Y' Z' : Finset V} (hy : i ∈ Y') (hz : i ∈ Z') :
    h.μ.mass i * K.total C n Y Z a b *
      ((h.armA hn).gain n t i v * (h.armB hn).gain n u i v) =
      K.entry C n Y' Z' (h.tiltA hn hv t ht ht') (h.tiltB hn hv u hu hu') i := by
  have ha : (K.redF C).row n (h.tiltA hn hv t ht ht') i =
      (K.redF C).row n a i * (h.armA hn).gain n t i v :=
    (h.armA hn).change_factor (h.activeA hn hv) ht ht' hn (h.activeA hn hi)
  have hb : (K.blueF C).row n (h.tiltB hn hv u hu hu') i =
      (K.blueF C).row n b i * (h.armB hn).gain n u i v :=
    (h.armB hn).change_factor (h.activeB hn hv) hu hu' hn (h.activeB hn hi)
  rw [h.mass,entry,entry,ite_eq_left (h.live hi).1,ite_eq_left ⟨hy,hz⟩,ha,hb]
  ring

end Overlaps.Cert.Calibration.Maximal
