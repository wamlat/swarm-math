import Subthree.SubsequenceFilter

/-! Preserve the admissibility of each generator in a finite linear combination. The particular combination may be chosen before taking the subsequence. -/
noncomputable section
namespace Subthree.Ultra
open Real Filter Finset
open scoped Topology RealInnerProductSpace

namespace Retain

theorem fixed {p : Prop} (h : p) : Retain (fun _ => p) :=
  ⟨⊤,inferInstance,le_top,fun _ _ => h⟩

theorem every {B : Type} [Countable B] {S : Filter ℕ → B → Prop}
    (h : ∀ b, Retain (fun F => S F b)) : Retain (fun F => ∀ b, S F b) :=
  all (S := fun b F => S F b) h

theorem span {V : Type} [AddCommGroup V] [Module ℝ V] {T : Set V} {B : Filter ℕ → Set V}
    (h : ∀ x ∈ T, Retain fun F => x ∈ B F)
    {x : V} (hx : x ∈ Submodule.span ℝ T) :
    Retain fun F => x ∈ Submodule.span ℝ (B F) := by
  induction hx using Submodule.span_induction with
  | mem v hv => exact (h v hv).mono fun _ g => Submodule.subset_span g
  | zero => exact ⟨⊤,inferInstance,le_top,fun _ _ => Submodule.zero_mem _⟩
  | add u v _ _ hu hv => exact (hu.and hv).mono fun _ g => Submodule.add_mem _ g.1 g.2
  | smul c v _ hv => exact hv.mono fun _ g => Submodule.smul_mem _ c g

theorem accuracy {P : ℝ → ℕ → Prop} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, P ε i)
    (mono : ∀ i ε δ, ε ≤ δ → P ε i → P δ i) :
    Retain (fun F => ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, P ε i) := by
  apply (all (S := fun m F => ∀ᶠ i in F, P (allowance m) i)
    (fun m => event (h _ (allowance_pos m)))).mono
  intro F hF ε he
  obtain ⟨m,hm⟩ := (allowance_limit.eventually (ge_mem_nhds he)).exists
  exact (hF m).mono fun i hi => mono i _ _ hm hi

end Retain

end Subthree.Ultra
