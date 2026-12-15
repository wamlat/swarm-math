import Subthree.ExtraRefinement

/-! Finite joins have subpolynomial log cardinality. The common
partition can refine a previously fixed observation. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Overlaps Labels Observe Ultra
open Mixed (residual)

variable {W V L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  [∀ i, Fintype (L i)] {n : ℕ → ℕ}

lemma log_join {A : Type} [Fintype A] [DecidableEq A] (z w : A → A) :
    size (Observe.join z w) ≤ size z + size w := by
  rcases isEmpty_or_nonempty A with hi|hi
  · simp [size,cells]
  have pos (u : A → A) : 0 < ((cells u).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,mem_image_of_mem u (mem_univ hi.some)⟩)
  have hin : Set.InjOn (fun x : A => (z x,w x)) ↑(cells (Observe.join z w)) := by
    intro i hi j hj h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hj
    rw [join_iff]
    exact Prod.mk.inj ((join_spec z w i).symm.trans (h.trans (join_spec z w j)))
  have hs : (cells (Observe.join z w)).image (fun x => (z x,w x)) ⊆ cells z ×ˢ cells w := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩
  have h := card_le_card hs
  rw [card_image_of_injOn hin,card_product] at h
  rw [size,size,size,← Real.log_mul (pos z).ne' (pos w).ne']
  apply Real.log_le_log (pos _)
  exact_mod_cast h

structure Partition (W : ℕ → Type) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (n : ℕ → ℕ) where
  part : ∀ i, W i → W i
  size_bound : ∃ b : ℕ → ℝ, Rates.Slow b ∧ ∀ᶠ i in U, size (part i) ≤ b (n i)

variable [∀ i, DecidableEq (W i)]

namespace Partition
variable (P Q : Partition W n)

def Finer := ∀ᶠ i in U, Refines (P.part i) (Q.part i)

lemma refl : P.Finer P := Eventually.of_forall fun _ _ _ h => h

lemma Finer.trans {P Q S : Partition W n} (h : P.Finer Q) (g : Q.Finer S) : P.Finer S := by
  filter_upwards [h,g] with i hi gi using hi.trans gi

def merge : Partition W n where
  part i := Observe.join (P.part i) (Q.part i)
  size_bound := by
    obtain ⟨b,hb,hu⟩ := P.size_bound
    obtain ⟨c,hc,hv⟩ := Q.size_bound
    refine ⟨_,hb.add hc,?_⟩
    filter_upwards [hu,hv] with i hi hj using (log_join _ _).trans (add_le_add hi hj)

lemma merge_left : (P.merge Q).Finer P := Eventually.of_forall fun _ => join_finer _ _
lemma merge_right : (P.merge Q).Finer Q := Eventually.of_forall fun _ => join_known _ _

theorem finite {D : Type} (s : Finset D) (a : D → Partition W n) :
    ∃ Q : Partition W n, Q.Finer P ∧ ∀ j ∈ s, Q.Finer (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨P,P.refl,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨Q,hq,ha⟩ := ih
    refine ⟨Q.merge (a j),(Q.merge_left _).trans hq,?_⟩
    intro l hl
    rcases mem_insert.mp hl with rfl|hl
    · exact Q.merge_right _
    exact (Q.merge_left _).trans (ha l hl)

end Partition
end Subthree.Frob
