import Subthree.Coefficients

/-! Use the small-mark adjustment on S and the positive product
increment on its complement. This constructs an actual Route. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real MeasureTheory
open scoped Classical

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {B : Window Ω M} {a : Model Ω M} {μ : Measure Ω} {j : Bool}
  {t W P ρ m : ℝ} {D : M → ℝ} {S : Set M} {c : Coeff t}

namespace Region
variable (h : Region B a j c D S ρ) (r : Rates a j c ρ m W P)

def G (_h : Region B a j c D S ρ) (i : M) :=
  if i ∈ S then c.star (a.jump j i) (D i) - a.B j c.v.val i else 0

def A (_h : Region B a j c D S ρ) (i : M) :=
  if i ∈ S then exp (D i-a.B j t i)-1 else 0

def U (_h : Region B a j c D S ρ) (i : M) :=
  if i ∈ S then 0 else exp (D i-a.B j t i) - exp (a.B j c.q i-a.B j t i)

def credit (_h : Region B a j c D S ρ) (i : M) :=
  if i ∈ S then c.inc (a.jump j i) (a.jump (!j) i) (D i)
  else c.tail (a.jump j i) (a.jump (!j) i) (D i)

lemma bg : Bdd B h.G :=
  Bdd.choose h.meas (((h.bdd.sub ((h.localData.bdd j).scale (1-c.β))).div c.β).sub
    (h.localData.linear j c.v.val)) (Bdd.const _ _)

lemma ba : Bdd B h.A :=
  Bdd.choose h.meas ((h.bdd.sub (h.localData.linear j t)).normed) (Bdd.const _ _)

lemma bu : Bdd B h.U :=
  Bdd.choose h.meas (Bdd.const _ _) ((h.bdd.sub (h.localData.linear j t)).ex.sub
    (((h.localData.linear j c.q).sub (h.localData.linear j t)).ex))

lemma gn (i : M) : 0 ≤ h.G i := by
  unfold G
  split
  · rename_i hi
    have hy := h.localData.pos (!j) i
    have hx : a.jump j i ≤ a.B j t i :=
      le_add_of_nonneg_right (mul_nonneg (c.vn.trans c.vt) hy)
    exact sub_nonneg.mpr ((c.below hy).trans ((h.small i hi).trans
      (c.high (hx.trans (h.small i hi)))))
  · exact le_rfl

lemma an (i : M) : 0 ≤ h.A i := by
  unfold A
  split
  · exact sub_nonneg.mpr (one_le_exp_iff.mpr (sub_nonneg.mpr (h.small i ‹_›)))
  · exact le_rfl

lemma un (i : M) : 0 ≤ h.U i := by
  unfold U
  split
  · exact le_rfl
  · exact sub_nonneg.mpr (exp_le_exp.mpr (sub_le_sub (h.large i ‹_›) le_rfl))

lemma center (i : M) :
    c.β*(a.B j c.v.val i+h.G i)+(1-c.β)*a.jump j i =
      if i ∈ S then D i else a.B j c.q i := by
  unfold G
  split
  · rw [show a.B j c.v.val i+(c.star (a.jump j i) (D i) - a.B j c.v.val i) = c.star (a.jump j i) (D i) by ring]
    exact c.balance _ _
  · unfold Model.B Coeff.q; ring

def route (h : Region B a j c D S ρ) (r : Rates a j c ρ m W P) : Route a D j t W P where
  v := c.v
  r := c.r
  β := c.β
  hb := ⟨c.pos.le,c.top⟩
  mix := c.mix
  L := r.L
  N := r.N
  first := r.first
  second := r.second
  hw := r.hw
  hp := r.hp
  C := c.C
  hc := c.hc
  G := h.G
  A := h.A
  U := h.U
  gm := h.bg.meas
  am := h.ba.meas
  um := h.bu.meas
  gn := h.gn
  an := h.an
  un := h.un
  base := by
    intro i
    rw [h.center]
    unfold A
    split
    · exact le_of_eq (by ring)
    · rw [add_zero]
      exact exp_le_one_iff.mpr (sub_nonpos.mpr
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right c.qt (h.localData.pos (!j) i))))
  cover := by
    intro i
    rw [h.center]
    unfold U
    split <;> exact le_of_eq (by ring)

lemma finite : (h.route r).Finite B := by
  let _ := h.localData.finite
  exact ⟨fun j => (h.localData.bdd j).int, h.bdd.normed.int,
    ((h.localData.linear j c.v.val).ex.mul h.bg.normed).int,
    ((h.localData.linear j t).ex.mul h.ba).int,
    ((h.localData.linear j t).ex.mul h.bu).int⟩

end Region
end Subthree.Poisson
