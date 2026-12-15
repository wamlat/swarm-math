import Subthree.MatrixInput

/-! Both matrices on the common set of retained rows satisfy the finite
input estimates. The second law also covers the inactive case. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Ent
open scoped Topology
open Overlaps.Cert (Arm)
variable {s : Setting} {P : Plan s}

open Weighted

namespace State
variable (x : State P)

def entries (j : Bool) (i : Subtype x.retained) (y : x.V) : ℝ :=
  if j then Matrix.L x.red x.K.n i.val y else Matrix.L x.blue x.K.n i.val y

def columnLaw (j : Bool) : Weights x.V := if j then x.a.1 else x.b.1

def factor (j : Bool) : ℝ :=
  if j then Matrix.scale x.red x.K.n else Matrix.scale x.blue x.K.n

def X (j : Bool) := gram (x.columnLaw j) (x.entries j) (x.factor j)
def dualX (j : Bool) := gram x.law (Weighted.flip (x.entries j)) (x.factor j)

lemma inactive_zero (h : s.u = 0) (i : Subtype x.retained) (y : x.V) :
    x.entries false i y = 0 := by
  have he : x.blue.H i.val = fun _ => 1 :=
    funext (x.blue.inactive (x.K.bzero.mpr h) i.val)
  change Matrix.L x.blue x.K.n i.val y = 0
  rw [Matrix.L,he,Weights.mean_const,sub_self,mul_zero]

theorem transfer (j : Bool) (i v : Fin x.count) :
    (x.col j).overlap Finset.univ i v = x.X j (x.rows i) (x.rows v) := by
  cases j
  · change (Matrix.column x.blue x.K.n x.label (Nat.zero_lt_of_lt x.K.hn)).overlap Finset.univ i v =
      gram x.blue.ν (fun (w : Subtype x.retained) => Matrix.L x.blue x.K.n w.val) _ _ _
    rw [Matrix.overlap,gram_eq]
    simp only [Weights.mean,label,mul_assoc]
    rfl
  · change (Matrix.column x.red x.K.n x.label (Nat.zero_lt_of_lt x.K.hn)).overlap Finset.univ i v =
      gram x.red.ν (fun (w : Subtype x.retained) => Matrix.L x.red x.K.n w.val) _ _ _
    rw [Matrix.overlap,gram_eq]
    simp only [Weights.mean,label,mul_assoc]
    rfl

end State

def Setting.price (s : Setting) (j : Bool) :=
  if j then 1/s.w else if 0 < s.u then s.u/s.w else 1/s.w

namespace Run
variable (R : Run P)

def ready (i : ℕ) (j : Bool) : Prop :=
  let x := R.x i
  Input x.law (x.columnLaw j) (x.entries j) x.K.n (x.factor j) (s.price j) R.δ R.c

theorem ready_red : ∀ᶠ i in atTop, R.ready i true := by
  filter_upwards [R.red_operator,R.red_estimates] with i ho he
  let x := R.x i
  have hr : R.c ≤ x.red.β := (R.shifts i).symm.trans_le x.witness.left
  refine ⟨x.npos,Matrix.scale_lower x.red _,Matrix.scale_upper _ _ R.hc hr x.red_degree,?_,
    cost_pos (one_div_pos.mpr s.hw) R.hc _,ho,he⟩
  intro v y
  have hv : 0 < x.red.Δ v.val :=
    (x.witness.top.red_stat _).active x.witness.top.pos x.K.hn _ v.property.1
  exact Matrix.size_limit _ x.big R.hc hr hv v.property.2.1 y

theorem ready_blue : ∀ᶠ i in atTop, R.ready i false := by
  rcases s.hu.eq_or_lt with h|h
  · filter_upwards [R.ready_red] with i hi
    let x := R.x i
    have hb : R.c ≤ x.blue.β := (R.shifts i).symm.trans_le x.witness.right
    have hu : s.price false = s.price true := by simp [Setting.price,← h]
    unfold ready
    rw [hu]
    exact Input.zero hi (x.inactive_zero h.symm) (Matrix.scale_lower x.blue _)
      (Matrix.scale_upper _ _ R.hc hb x.blue_degree)
  filter_upwards [R.blue_operator h,R.blue_estimates h] with i ho he
  let x := R.x i
  have hb : R.c ≤ x.blue.β := (R.shifts i).symm.trans_le x.witness.right
  have hu : s.price false = s.u/s.w := by simp [Setting.price,h]
  unfold ready
  rw [hu]
  refine ⟨x.npos,Matrix.scale_lower x.blue _,Matrix.scale_upper _ _ R.hc hb x.blue_degree,?_,
    cost_pos (div_pos h s.hw) R.hc _,ho,he⟩
  intro v y
  have hv : 0 < x.blue.Δ v.val :=
    (x.witness.top.blue_stat _).active x.witness.top.pos x.K.hn _ v.property.1
  exact Matrix.size_limit _ x.big R.hc hb hv v.property.2.2 y

theorem inputs : ∀ᶠ i in atTop, ∀ j, R.ready i j := by
  filter_upwards [R.ready_red,R.ready_blue] with i hr hb
  intro j
  cases j <;> assumption

theorem overlaps : ∀ᶠ i in atTop, ∀ j,
    let x := R.x i
    let u := s.price j
    let b := cost u R.δ R.c
    let a := rate u R.δ R.c
    0 < a / (2/R.c) ∧
    Control x.law (x.X j) x.K.n b (2/R.c) a (rowBudget u R.δ) ∧
    Control (x.columnLaw j) (x.dualX j) x.K.n b (2/R.c) a (2*exp 1) := by
  filter_upwards [R.inputs] with i hi
  exact fun j => ⟨Input.rate_pos (hi j), Input.control (hi j)⟩

end Run
end Subthree
