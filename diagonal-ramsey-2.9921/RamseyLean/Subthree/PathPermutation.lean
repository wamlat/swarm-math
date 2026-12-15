import Subthree.PathPositions

/-! The tuple lists agree up to permutation for every choice of values, with all repetitions. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {I M E : Type} {S T : Finset I} {a : Fin k → I}
open Poisson
variable {p : Points M}

lemma listOn_perm (S : Finset I) (y : I → M) (k : ℕ) :
    (listOn S k y).Perm ((asPoints S y).tuples k) := by
  let p := asPoints S y
  let e := (Fintype.equivFin (p.slots k)).symm
  let f := (positions S y k) ∘ e
  have hf : Function.Injective f := (positions_inj S y k).comp e.injective
  have hp : (choices S k).toList.Perm (List.ofFn f) := by
    rw [List.perm_ext_iff_of_nodup (nodup_toList _) (List.nodup_ofFn.mpr hf)]
    intro a
    rw [mem_toList,List.mem_ofFn,← positions_range S y]
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨e.symm b,by simp only [f,Function.comp_apply,Equiv.apply_symm_apply]⟩
    exact fun ⟨j,hj⟩ => ⟨e j,hj⟩
  have ht := hp.map (fun a => y ∘ a)
  rw [List.map_ofFn] at ht
  exact ht

lemma listOn_tally (S : Finset I) (k : ℕ) (y : I → M) (f : (Fin k → M) → ℝ≥0∞) :
    ∑ i : Fin (listOn S k y).length, f ((listOn S k y).get i) =
      ∑ a ∈ choices S k, f (y ∘ a) := by
  rw [← listOn_sum]
  exact Ramsey.Tally.sum (fun _ : Unit => listOn S k y) f ()

end Subthree.Frob.Prefix
