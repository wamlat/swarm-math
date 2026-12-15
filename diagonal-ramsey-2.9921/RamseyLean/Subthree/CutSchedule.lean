import Subthree.DeletionPairing

/-! Process cuts in order of the size of their smaller side, allowing ties in arbitrary order. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)

open Slots
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty I]
  {S T B C₀ D E : Finset A} {z y : Vec (A → I)}
  {d q t ε δ : ℝ}

variable {m x : Vec (A → I)} {H₀ ξ τ : ℝ}

variable {R₀ : Finset (Finset A)} {j : ℕ}

def targets (A : Type) [Fintype A] [DecidableEq A] : Finset (Finset A) :=
  univ.filter fun S => S.Nonempty ∧ 2*S.card ≤ Fintype.card A

lemma target_iff : S ∈ targets A ↔ S.Nonempty ∧ S.card ≤ Sᶜ.card := by
  rw [targets,mem_filter,Finset.card_compl]
  have ht : S.card ≤ Fintype.card A := card_le_univ S
  simp only [mem_univ,true_and]
  exact and_congr_right fun _ => by omega

structure Schedule (R₀ : Finset (Finset A)) : Prop where
  sub : R₀ ⊆ targets A
  prior : ∀ S ∈ R₀, ∀ T : Finset A, T.Nonempty → T.card < S.card → T ∈ R₀

lemma all_schedule (A : Type) [Fintype A] [DecidableEq A] : Schedule (targets A) := by
  refine ⟨Subset.rfl,?_⟩
  intro S hs T ht hl
  have hm := (mem_filter.mp hs).2.2
  exact mem_filter.mpr ⟨mem_univ _,ht,by omega⟩

lemma Schedule.before (h : Schedule R₀) (hm : ∀ T ∈ R₀, T.card ≤ S.card) :
    Schedule (R₀.erase S) := by
  refine ⟨fun T ht => h.sub (mem_of_mem_erase ht),?_⟩
  intro T ht U hu hl
  have hb := mem_of_mem_erase ht
  exact mem_erase.mpr ⟨fun he => (hl.trans_le (hm T hb)).ne (congrArg card he),h.prior T hb U hu hl⟩

lemma Schedule.differences (h : Schedule R₀) (hs : S ∈ R₀) (ht : T.card ≤ S.card)
    (hc : ¬Compatible S T) :
    S \ T ∈ R₀.erase S ∧ T \ S ∈ R₀.erase S := by
  have he : ¬ Compatible T S := by
    rintro (h|h|h)
    · exact hc (Or.inr (Or.inl h))
    · exact hc (Or.inl h)
    exact hc (Or.inr (Or.inr h.symm))
  obtain ⟨hu,hl⟩ := smaller_difference hc
  obtain ⟨hv,hk⟩ := smaller_difference he
  have hx := hk.trans_le ht
  exact ⟨mem_erase.mpr ⟨ne_of_apply_ne card hl.ne,h.prior S hs _ hu hl⟩,
    mem_erase.mpr ⟨ne_of_apply_ne card hx.ne,h.prior S hs _ hv hx⟩⟩

end Trim

end Residual

end Subthree.Frob
