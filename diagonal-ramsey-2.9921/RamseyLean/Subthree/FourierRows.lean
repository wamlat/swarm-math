import Subthree.Minima

/-! Exact statements of the still unproved independent marginal
bounds. They do not involve a graph, a colour, or a choice of prices. -/
noncomputable section
namespace Subthree.Marginal
open Real MeasureTheory Compare
open scoped ENNReal
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {a : Ramsey.Model Ω M} {b : Budget}

namespace PairRow
variable (r : PairRow)
def s := (r.i:ℝ)/50
def t := (r.j:ℝ)/50
def z := (r.k:ℝ)/100
def bound := (r.value:ℝ)/100000000
def score (x : Plane) := ENNReal.ofReal
  (min (exp (x.1+r.t*x.2-r.z/2)) (exp (r.s*x.1+x.2+r.z/2)))

def Valid : Prop :=
  ∀ (ν η : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (d : Spectrum ν) (e : Spectrum η),
    r.band.L ≤ V ν → V ν ≤ 5 → r.band.L ≤ V η → V η ≤ r.band.U →
    (∀ n, d.c n ≤ 1) → (∀ n, e.c n ≤ r.band.cap) →
    ENNReal.ofReal r.bound < ∫⁻ z, r.score z ∂ν.prod η

/-- j is the first variable in the row and has the larger variance. -/
def Matches (j : Bool) (b : Budget) :=
  b.P+b.Q ≤ r.bound ∧
    if j then b.t = r.t ∧ b.s = r.s ∧ b.u = exp (-r.z/2) ∧ b.v = exp (r.z/2)
    else b.s = r.t ∧ b.t = r.s ∧ b.v = exp (-r.z/2) ∧ b.u = exp (r.z/2)

lemma right (h : r.Matches true b) (x : Plane) : b.score x = r.score x := by
  obtain ⟨ht,hs,hu,hv⟩ := (show b.t = r.t ∧ b.s = r.s ∧ b.u = _ ∧ b.v = _ from h.2)
  unfold Test.score Test.red Test.blue score
  simp only [ht,hs,hu,hv,← exp_add]
  congr 3 <;> ring

lemma left (h : r.Matches false b) (x : Plane) : b.score x = r.score x.swap := by
  obtain ⟨hs,ht,hv,hu⟩ := (show b.s = r.t ∧ b.t = r.s ∧ b.v = _ ∧ b.u = _ from h.2)
  unfold Test.score Test.red Test.blue score
  rw [min_comm]
  simp only [ht,hs,hu,hv,← exp_add,Prod.fst_swap,Prod.snd_swap]
  congr 3 <;> ring

lemma measurable : Measurable r.score := by unfold score; fun_prop

lemma orient [IsProbabilityMeasure μ] (j : Bool) (h : r.Matches j b) :
    (∫⁻ z, b.score z ∂independent (μ.map (pair a))) =
    ∫⁻ z, r.score z ∂(marginal a μ j).prod (marginal a μ (!j)) := by
  let _ := marginal_prob (μ := μ) a true
  let _ := marginal_prob (μ := μ) a false
  rw [product_law]
  cases j
  · simp only [Bool.not_false]
    rw [← Measure.prod_swap (μ := marginal a μ true) (ν := marginal a μ false), lintegral_map r.measurable measurable_swap]
    exact lintegral_congr (r.left h)
  · exact lintegral_congr (r.right h)

end PairRow

namespace SoloRow
variable (r : SoloRow)
def s := (r.i:ℝ)/1000
def z := (r.k:ℝ)/1000
def bound := (r.value:ℝ)/100000000
def score (x : ℝ) := ENNReal.ofReal (min (exp x) (exp (r.s*x+r.z)))

def Valid : Prop :=
  ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (d : Spectrum ν),
    V ν ≤ 1 → (∀ n, d.c n ≤ 1) →
    ENNReal.ofReal r.bound < ∫⁻ z, r.score z ∂ν

def Matches (b : Budget) :=
  b.P+b.Q ≤ r.bound ∧ b.s = r.s ∧ b.u = 1 ∧ b.v = exp r.z

lemma align (h : r.Matches b) (x : ℝ) : b.score (x,0) = r.score x := by
  obtain ⟨_,hs,hu,hv⟩ := h
  unfold Test.score Test.red Test.blue score
  simp only [hs,hu,hv,mul_zero,add_zero,zero_add,one_mul,← exp_add,add_comm]

end SoloRow

structure FourierBounds : Prop where
  pair : ∀ r ∈ pairs, r.Valid
  single : ∀ r ∈ solo, r.Valid

end Subthree.Marginal
