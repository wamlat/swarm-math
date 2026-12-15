import Subthree.MeckeTransfer

/-! For every ordered trial the subtraction in the definition of the trial cancels all inserted jumps. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}
variable {f g : Space → ℝ} {y : Fin k → Space}
variable [IsProbabilityMeasure P] {Y : Ω → ℝ} {φ : ℕ → ℕ}
open Compare Ramsey
variable {a : Ramsey.Model Ω Space} {j : Bool} {t : ℝ}

def View.deleted (a : Ramsey.Model Ω Space) (j : Bool) (t : ℝ)
    (p : View Plane k × (Bool → ℝ)) :=
  (if j then p.1.reg.1 else p.1.reg.2) + p.2 j +
    t * ((if j then p.1.reg.2 else p.1.reg.1) + p.2 (!j)) -
    ∑ i, a.B j t (p.1.tuple i)

lemma View.deleted_meas (a : Ramsey.Model Ω Space) (j : Bool) (t : ℝ) :
    Measurable (deleted (k := k) a j t) := by
  have hm : Measurable (fun p : View Plane k × (Bool → ℝ) => p.1.reg) :=
    reg_meas.comp measurable_fst
  have he (i : Bool) : Measurable (fun p : View Plane k × (Bool → ℝ) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact (((Measurable.ite (by simp) hm.fst hm.snd).add (he j)).add
    (measurable_const.mul ((Measurable.ite (by simp) hm.snd hm.fst).add (he (!j))))).sub
      ((a.ordered j t k).lossMeas.comp (tuple_meas.comp measurable_fst))

lemma Paths.deleted_original (D : Paths Ω) (a : Ramsey.Model Ω Space) (j : Bool) (t : ℝ)
    (z : Ω × (Fin k → Space)) :
    View.deleted a j t (D.original (pair a) z,fun i => a.residual i z.1) =
      (a.ordered j t k).reduced z := by
  cases j <;> rfl

lemma Paths.deleted_inserted (D : Paths Ω) (a : Ramsey.Model Ω Space) (j : Bool) (t : ℝ)
    (z : Ω × (Fin k → Space)) :
    View.deleted a j t (D.inserted (pair a) z,shifted a.residual a.jump z) =
      (a.ordered j t k).raw z.1 := by
  cases j <;> simp [View.deleted,inserted,pair,shifted,Model.ordered,Model.score,Mode.eval,
    Model.totalScore,Model.B,sum_add_distrib,← mul_sum] <;> ring

end Subthree.Frob.Prefix
