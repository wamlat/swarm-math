import Subthree.SoloCheck
import Subthree.ChooseRecord

/-! Integer inputs to the scalar verifier. The scale of each field
is 10^12. One natural holds consecutive fields of sixteen digits,
starting with the least significant field. -/
namespace Subthree.Numeric
open Real Poisson Ramsey

open Marginal

def slot (n i : ℕ) := n / (10000000000000000 ^ i) % 10000000000000000
def readQ (n i : ℕ) := fix (slot n i)

def loadCut (n : ℕ) : Cut := ⟨readQ n 0,readQ n 1,readQ n 2,readQ n 3⟩

def loadSide (t r : Q) (n : ℕ) : Side :=
  let β := readQ n 0
  let v := (t-(1-β)*r)/β
  ⟨⟨t,v,r,β,readQ n 1,readQ n 2⟩,
    ⟨readQ n 3,readQ n 4,⟨slot n 5,slot n 6⟩,⟨slot n 7,slot n 8⟩⟩,readQ n 9⟩

def scaled (i d : ℕ) : Q := num i / num d

lemma scaled_eq (i d : ℕ) : (scaled i d).v = (i:ℝ)/d := by
  simp [scaled]

def shift (k : ℤ) (d : ℕ) := (scaled k.toNat d).ehi * (scaled (-k).toNat d).decay

lemma shift_ok (k : ℤ) (d : ℕ) : exp ((k:ℝ)/d) ≤ (shift k d).v := by
  have he : (k:ℝ)/d = (scaled k.toNat d).v + -(scaled (-k).toNat d).v := by
    rw [scaled_eq,scaled_eq,← sub_eq_add_neg,← sub_div]
    congr 1
    exact_mod_cast (show k = (k.toNat:ℤ)-(-k).toNat by omega)
  rw [he,exp_add,shift,Q.mul]
  exact mul_le_mul (Q.ehi_ok _) (Q.decay_ok _) (exp_pos _).le (Q.nn _)

structure Site where
  p : Q
  μ : Q
  D : Q

def Site.market (x y : Site) (w K : Q) : Market := ⟨w*x.D,y.p,y.μ,K⟩

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {a : Model Ω M} {j : Bool} {W : ℝ}

structure Within (a : Model Ω M) (j : Bool) (x : Site) : Prop where
  hd : 0 < a.D j
  base : a.D j ≤ x.D.v
  p : 0 < x.p.v
  top : x.p.v ≤ 1
  μn : 0 ≤ a.μ j
  weight : a.μ j ≤ x.μ.v
  charge : ∀ t, 0 ≤ t → t < 1 → a.μ j*a.J j t ≤ x.μ.v*J x.p.v t

lemma Within.price {x y : Site} {w : Q} {c : Side} (hx : Within a j x) (hy : Within a (!j) y)
    (hp : 0 < W) (hw : W ≤ w.v) (hk : a.K (!j) c.b.r.v ≤ c.K.v) :
    Encloses a j W c.b (x.market y w c.K) := by
  refine ⟨hx.hd,hp,?_,hy.p,hy.top,hy.charge,?_⟩
  · change W*a.D j ≤ (w*x.D).v
    rw [Q.mul]
    exact mul_le_mul hw hx.base hx.hd.le w.nn
  · exact (mul_le_mul_of_nonneg_left hk hy.μn).trans
      (mul_le_mul_of_nonneg_right hy.weight c.K.nn)

def light (r : PairRow) (j : Bool) := if j then -r.k else r.k
def firstT (r : PairRow) (j : Bool) := scaled (if j then r.j else r.i) 50

noncomputable def Wt (r : PairRow) (j : Bool) := exp ((light r j:ℝ)/200)

structure Trial where
  i : ℕ
  cut : ℕ
  left : ℕ
  right : ℕ

namespace Trial
variable (t : Trial)
def row := pairs.getD t.i ⟨.b0,15,4,-9,88075887,61977900827154⟩

def duo (j : Bool) : Duo :=
  ⟨loadSide (firstT t.row j) (readQ t.left 10) t.left,
    loadSide (firstT t.row (!j)) (readQ t.right 10) t.right,loadCut t.cut⟩

def ok (x y : Site) (b : Band) (j : Bool) :=
  decide (t.i < pairs.length) && decide (t.row.band = b) &&
  (t.duo j).sum.le (scaled t.row.value 100000000) &&
  (t.duo j).ok (x.market y (shift (light t.row j) 200) (t.duo j).x.K)
    (y.market x (shift (light t.row (!j)) 200) (t.duo j).y.K)

def costs (a : Model Ω M) (j : Bool) :=
  a.K false (t.duo j).x.b.r.v ≤ (t.duo j).x.K.v ∧
  a.K true (t.duo j).y.b.r.v ≤ (t.duo j).y.K.v

end Trial
end Subthree.Numeric
