import Subthree.MeckeSigned

/-! On inserting any tuple, a window sum gains exactly the contributions of the positions in that window. -/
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

def View.total (r : ℕ) (f : Space → ℝ) (x : View Ξ k) := signedSum f (x.points r)

lemma View.total_meas (r : ℕ) (hf : Measurable f) :
    Measurable (total (Ξ := Ξ) (k := k) r f) :=
  (signed_meas hf).comp (points_meas r)

lemma signed_cloud (D : Paths Ω) (r : ℕ) (f : Space → ℝ) (ω : Ω) :
    signedSum f (D.cloud r ω) = D.total r Set.univ f ω := by
  rw [Paths.cloud,signed_atoms,Paths.total,D.members_all]

lemma scatter_visible (r : ℕ) (y : Fin k → Space) :
    (scatter y).restrict (visible r) =
      ∑ j ∈ univ.filter (fun i => y i ∈ visible r), Measure.dirac (y j) := by
  apply Measure.ext
  intro B hb
  rw [Measure.restrict_apply hb,scatter,Measure.finsetSum_apply,Measure.finsetSum_apply,sum_filter]
  exact sum_congr rfl fun j _ => by
    by_cases hj : y j ∈ visible r <;> simp [Measure.dirac_apply,Set.indicator,hj]

omit [MeasurableSpace Ξ] in
lemma Paths.original_total (D : Paths Ω) (G : Ω → Ξ) (r : ℕ) (f : Space → ℝ)
    (z : Ω × (Fin k → Space)) :
    View.total r f (D.original G z) = D.total r Set.univ f z.1 :=
  signed_cloud D r f z.1

omit [MeasurableSpace Ξ] in
lemma Paths.inserted_total (D : Paths Ω) (G : Ω → Ξ) (r : ℕ) (f : Space → ℝ)
    (z : Ω × (Fin k → Space)) :
    View.total r f (D.inserted G z) =
      D.total r Set.univ f z.1 + ∑ j, (visible r).indicator f (z.2 j) := by
  change signedSum f (D.cloud r z.1 + (scatter z.2).restrict (visible r)) = _
  have hm : ∀ g, posSum g (D.cloud r z.1) ≠ ⊤ := pos_atoms_finite _ _
  rw [scatter_visible,signed_add hm (pos_atoms_finite _ _),signed_cloud,
    signed_atoms,sum_filter]
  rfl

end Subthree.Frob.Prefix
