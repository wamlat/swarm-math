import Subthree.PathSectionLimit

/-! A single sequence of finite tests works at every one of countably many random tuples. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {I H : Type}

theorem sections_together [Fintype I] [Countable H] [IsFiniteMeasure P]
    (r : ℕ) {B : Set (I → Space)} (hb : MeasurableSet B)
    {f : H → Ω → I → Space} (hf : ∀ a, AEMeasurable (f a) P) :
    ∃ T : ℕ → Set (I → Space), (∀ n, T n ∈ sections I r) ∧
      ∀ᵐ x ∂P, ∀ a, ∀ᶠ n in atTop, (f a x ∈ T n ↔ f a x ∈ B) := by
  obtain ⟨T,ht,h⟩ := section_limit r (Measure.sum fun a => P.map (f a)) hb
  exact ⟨T,ht,ae_all_iff.mpr fun a => ae_of_ae_map (hf a) (Measure.ae_sum_iff.mp h a)⟩

lemma Paths.sections_marked [IsFiniteMeasure P] (D : Paths Ξ) (r : ℕ)
    {B : Set (Fin k → Space)} (hb : MeasurableSet B)
    {Y : Ω → Ξ} (hy : AEMeasurable Y P) :
    ∃ T : ℕ → Set (Fin k → Space), (∀ n, T n ∈ sections (Fin k) r) ∧
      ∀ᵐ x ∂P, ∀ᶠ n in atTop, D.marked r (T n) (Y x) = D.marked r B (Y x) := by
  obtain ⟨T,ht,h⟩ := sections_together r hb (f := fun (a : Fin k → ℕ) x => D.atRow (Y x) ∘ a)
    (fun a => (D.positions_meas a).comp_aemeasurable hy)
  refine ⟨T,ht,?_⟩
  filter_upwards [h] with x hx
  filter_upwards [(eventually_all_finset (choices (range (D.data (Y x) r).size) k)).mpr
    (fun a _ => hx a)] with n hn
  exact filter_congr hn

end Subthree.Frob.Prefix
