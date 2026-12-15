import Subthree.TriangularCoefficient

/-! Changing a single block adds its increment times the old coefficient on the complement. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

variable [Fintype A]

lemma remove_block (B : Finset A) (β : Finset A → ℝ) :
    series β = grow B (β B) (coeff β (univ.erase B)) := by
  unfold series coeff
  have hh := act_insert (notMem_erase B univ) β base
  rw [insert_erase (mem_univ B)] at hh
  exact hh

lemma erase_block (hn : ¬ B ⊆ S) (β : Finset A → ℝ) :
    series β S = coeff β (univ.erase B) S := by
  rw [remove_block B,grow,ite_eq_right (fun h => hn h.2),add_zero]

lemma series_change (hb : B.Nonempty) (h : ∀ C, C ≠ B → γ C = β C) (S : Finset A) :
    series γ S = series β S +
      if B ⊆ S then (γ B-β B)*series β (S \ B) else 0 := by
  have hr : coeff γ (univ.erase B) = coeff β (univ.erase B) :=
    act_congr (fun C hc => h C (mem_erase.mp hc).1) base
  have ⟨i,hi⟩ := hb
  have hn : ¬ B ⊆ S \ B := fun hu => (mem_sdiff.mp (hu hi)).2 hi
  rw [erase_block hn,remove_block B,remove_block B β,hr,grow,grow]
  by_cases hs : B ⊆ S
  · rw [ite_eq_left ⟨hb,hs⟩,ite_eq_left ⟨hb,hs⟩,ite_eq_left hs]
    ring
  · simp [hs]

end Slots

end Subthree.Frob
