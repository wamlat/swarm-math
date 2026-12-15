import Subthree.PathMatchWays

/-! For any repeated word of visible marks the expected number of assignments is the product of its intensities. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {J : Type} [Fintype J]
open Labels
variable {a : Fin k → Mark s} {h : r ≤ s}

def orderVector {I : Type} (t : Fin k → I) (j : I) := Fintype.card (Occurs t j)

theorem Paths.Law.matching_mean (hp : D.Law P) (ha : ∀ j, inside h (a j)) :
    Integrable (fun ω => ((D.matching r a ω).card:ℝ)) P ∧
      (∫ ω, ((D.matching r a ω).card:ℝ) ∂P) =
        ∏ j, ∫ ω, (counts D.data s (a j) ω:ℝ) ∂P := by
  let A := univ.image a
  let t : Fin k → ↥A := fun j => ⟨a j,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
  let b := fun x : ↥A => x.val
  have he : (fun ω => ((D.matching r a ω).card:ℝ)) = Poisson.falling
      (fun x => counts D.data s (b x)) (orderVector t) :=
    funext (D.matching_card (h := h) (b := b) Subtype.val_injective t ha)
  rw [he]
  have ht := (hp.factorials s).mixed A (orderVector t)
  exact ⟨ht.1,ht.2.trans (Lists.slots_product t
    (fun x => ∫ ω, (counts D.data s (b x) ω:ℝ) ∂P)).symm⟩

lemma count_integral {f : Ω → ℕ} (hf : Integrable (fun ω => (f ω:ℝ)) P) :
    (∫⁻ ω, (f ω:ℝ≥0∞) ∂P) = ENNReal.ofReal (∫ ω, (f ω:ℝ) ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf
    (Eventually.of_forall fun ω => Nat.cast_nonneg _)]
  simp only [ENNReal.ofReal_natCast]

end Subthree.Frob.Prefix
