import Subthree.BiasRoot

/-! The parametrization of rooted blocks by two subsets is bijective. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Tensor.Rooted
variable {H : J → Ω → ℝ} [DecidableEq A] [DecidableEq B]
variable {s : A → Bool} {r n : ℕ}

variable {p : A → Prop} {D : Finset (Fin r)} {U : Finset (Fin n)}

lemma pick_inj {D' : Finset (Fin r)} {U' : Finset (Fin n)}
    (h : pick D U = pick D' U') : D = D' ∧ U = U' := by
  constructor
  · ext i
    have he := congrFun h (.inl i.succ)
    apply not_iff_not.mp
    simpa [pick] using he
  ext i
  exact Iff.of_eq (congrFun h (.inr i))

lemma pick_surj {q : Word r n → Prop} (hq : q (root r n)) :
    ∃ (D : Finset (Fin r)) (U : Finset (Fin n)), pick D U = q := by
  refine ⟨univ.filter (fun i => ¬q (.inl i.succ)),univ.filter (fun i => q (.inr i)),?_⟩
  funext a
  cases a with
  | inl i =>
    cases i using Fin.cases with
    | zero => simpa [root,pick] using hq
    | succ j => simp [pick]
  | inr i => simp [pick]

theorem pick_sum (r n : ℕ) (f : (Word r n → Prop) → ℝ) :
    (∑ q ∈ choices (root r n), f q) =
      ∑ D : Finset (Fin r), ∑ U : Finset (Fin n), f (pick D U) := by
  symm
  rw [← Fintype.sum_prod_type (fun z => f (pick z.1 z.2))]
  refine sum_bij (fun z _ => pick z.1 z.2) (fun _ _ => picked _ _)
    (fun _ _ _ _ he => Prod.ext (pick_inj he).1 (pick_inj he).2) ?_ (fun _ _ => rfl)
  intro q hq
  obtain ⟨D,U,he⟩ := pick_surj ((eligible _ _).mp hq)
  exact ⟨(D,U),mem_univ _,he⟩

end Subthree.Frob.Loeb.Bias
