import Subthree.FourRegions

/-! After a deletion, every earlier operator estimate increases by at most the contribution of the two difference sets. -/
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

def nextCost (a b : ℝ) := b+b*(a⁻¹*b)

lemma next_ge (ha : 0 < a) (hb : 0 ≤ b) : b ≤ nextCost a b :=
  le_add_of_nonneg_right (by positivity)

lemma Deletion.update (h : Deletion S z y a) (ha : 0 < a)
    (hb : 0 ≤ b) (hz : Op (cut T z) b)
    (hc : ¬Compatible S T → Op (cut (S \ T) z) b ∧ Op (cut (T \ S) z) b) :
    Op (cut T y) (nextCost a b) := by
  intro _ _ X
  by_cases he : Compatible S T
  · exact Op.weaken (h.preserve he hb hz) (next_ge ha hb) X
  have hh := Op.sub hz (h.cross ha hb (hc he).1 (hc he).2) X
  have hu : cut T z - cut T (z-y) = cut T y := by
    change cut T z - (cut T z - cut T y) = _
    rw [sub_sub_cancel]
  rw [hu] at hh
  exact hh

omit [Fintype A] in
lemma smaller_difference (hc : ¬Compatible S T) :
    (S \ T).Nonempty ∧ (S \ T).card < S.card := by
  have ht : ¬ S ⊆ T := fun h => hc (Or.inl h)
  have hd : ¬ Disjoint S T := fun h => hc (Or.inr (Or.inr h))
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp hd
  refine ⟨sdiff_nonempty.mpr ht,card_lt_card ⟨sdiff_subset,?_⟩⟩
  intro hs
  exact (Finset.mem_sdiff.mp (hs hx)).2 hy

end Trim

end Residual

end Subthree.Frob
