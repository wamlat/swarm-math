import Subthree.LoebSlabPrefix

/-! Finite rectangular correlation for singular centred Gaussians suffices for the two quadratic forms. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
  [Fintype A] [Fintype B] {s : A → J} {t : B → J}

def BoxCorrelation :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {A B : Type} [Fintype A] [Fintype B] {X : A → Ω → ℝ} {Y : B → Ω → ℝ},
    Family ν (Sum.elim X Y) → ∀ (a : A → ℝ) (b : B → ℝ),
      ν (slabs X a) * ν (slabs Y b) ≤ ν (slabs X a ∩ slabs Y b)

omit [MeasurableSpace Ω] in
lemma negative_square_ray (s : A → J) {a : ℝ} (ha : a < 0) :
    {ω | squares H s ω ≤ a} = ∅ := by
  ext ω
  have hn : 0 ≤ squares H s ω := sum_nonneg fun _ _ => sq_nonneg _
  exact iff_of_false (not_le_of_gt (ha.trans_le hn)) (Set.notMem_empty _)

theorem BoxCorrelation.squares (hc : BoxCorrelation) : SquareCorrelation := by
  intro Ω _ ν _ J H h A B _ _ s t a b
  change ν {ω | Loeb.squares H s ω ≤ a} * ν {ω | Loeb.squares H t ω ≤ b} ≤
    ν ({ω | Loeb.squares H s ω ≤ a} ∩ {ω | Loeb.squares H t ω ≤ b})
  rcases lt_or_ge a 0 with ha | ha
  · simp [negative_square_ray s ha]
  rcases lt_or_ge b 0 with hb | hb
  · simp [negative_square_ray t hb]
  rw [← balls_inter s ha,← balls_inter t hb]
  apply decreasing_pairs (h.balls s a) (h.balls t b) (balls_decreasing _ _) (balls_decreasing _ _)
  intro n
  have hj : Family ν (Sum.elim (axes H s n) (axes H t n)) := by
    apply h.forms
    rintro (i|i)
    · exact ⟨A,_,directions A i.val,s,rfl⟩
    · exact ⟨B,_,directions B i.val,t,rfl⟩
  exact hc hj _ _

end Subthree.Frob.Loeb
