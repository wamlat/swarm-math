import Subthree.ColumnAction

/-! A contraction on a group of slots acts by a contraction on every containing group. -/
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

def Acts (S : Finset A) (z y : Vec (A → I)) := Shrink (cut S y) (cut S z)

omit [Fintype I] in
lemma reassociate (h : Together S B T) (z : Vec (A → I))
    (x : Key S I) (u : Key B I) (v : Key Tᶜ I) :
    cut T z (flipKey (h.join I) (u,x)) v =
      cut S z x (h.out.join I (v,u)) := by
  exact congrArg (fun t => z t ()) (join_parts h.1 h.2 x u v)

lemma Acts.extend (hz : Acts S z y) (h : Together S B T) : Acts T z y := by
  obtain ⟨P,hp,he⟩ := hz
  apply Shrink.reindex (flipKey (h.join I)) (Equiv.refl _)
  apply Shrink.extra hp
  intro u x v
  simp only [Matrix.submatrix_apply,Equiv.refl_apply,reassociate h]
  rw [he,Matrix.mul_apply]

omit [Fintype A] in
lemma subset_join (h : S ⊆ T) : Together S (T \ S) T := by
  constructor
  · exact disjoint_left.mpr fun _ hs ht => (mem_sdiff.mp ht).2 hs
  ext a
  have hi : a ∈ S → a ∈ T := fun ha => h ha
  rw [mem_union]
  constructor
  · exact fun h => h.elim hi (fun h' => (Finset.mem_sdiff.mp h').1)
  intro ha
  by_cases hs : a ∈ S
  · exact Or.inl hs
  exact Or.inr (Finset.mem_sdiff.mpr ⟨ha,hs⟩)

lemma Acts.mono (hz : Acts S z y) (h : S ⊆ T) : Acts T z y :=
  hz.extend (subset_join h)

end Trim

end Residual

end Subthree.Frob
