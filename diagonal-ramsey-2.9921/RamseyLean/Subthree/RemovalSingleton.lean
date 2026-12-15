import Subthree.RemovalStats

/-! Selecting one point by an ordered tuple equals summing over the points in the window. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
open Ramsey Compare
variable {M : Type} [MeasurableSpace M] {τ : Trial Ω M} {κ : Measure (Ω × M)}
  {Λ : Measure M} {a : Ramsey.Model Ω Space} {j : Bool} {t : ℝ}

lemma choices_one {I : Type} (T : Finset I) (f : I → ℝ) :
    (∑ a ∈ choices T 1, f (a 0)) = ∑ i ∈ T, f i := by
  apply sum_bij (fun a _ => a 0)
  · exact fun _ ha => (mem_choices.mp ha).1 _
  · intro a _ b _ h
    funext i
    rw [Subsingleton.elim i 0,h]
  · intro i hi
    exact ⟨fun _ => i,mem_choices.mpr ⟨fun _ => hi,fun a b _ => Subsingleton.elim a b⟩,rfl⟩
  exact fun _ _ => rfl

def Paths.number (D : Paths Ω) (r : ℕ) (S : Set Space) (ω : Ω) : ℝ :=
  (D.members r S ω).card

lemma Paths.stat_one (D : Paths Ω) (a : Ramsey.Model Ω Space) (j : Bool) (r : ℕ)
    (S : Set Space) :
    D.stat r S (a.ordered j 0 1).reduced =
      (fun ω => D.number r S ω * a.totalScore j ω) - D.total r S (a.jump j) := by
  funext ω
  simp only [stat,Trial.reduced,Model.ordered,Model.score,Mode.eval,Model.B,zero_mul,add_zero,
    Fin.sum_univ_one,Function.comp_apply,atRow,Pi.sub_apply]
  rw [choices_one _ (fun i => a.totalScore j ω - a.jump j (D.track i ω)),
    sum_sub_distrib,sum_const,nsmul_eq_mul]
  rfl

end Subthree.Frob.Prefix
