import Subthree.UntouchedCopy

/-! Fourth tensor sums from quadratically many labels define bounded sections. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

variable {X : ∀ i, L i → Vec (Bool → I i)} {k : ℕ}

def SmallFrame (n : ℕ → ℕ) (X : ∀ i, L i → Vec (Bool → I i)) (k : ℕ) :=
  ∀ᶠ i in U, Frame (X i) ∧ Fintype.card (L i) ≤ k * n i ^ 2

lemma SmallFrame.count (h : SmallFrame n X k) (hn : Tendsto n U atTop) :
    ∀ᶠ i in U, ((n i:ℝ)⁻¹)^2 * Fintype.card (L i) ≤ (k:ℝ) := by
  filter_upwards [h,hn.eventually (eventually_gt_atTop 0)] with i hi hp
  have hp' : 0 < (n i:ℝ) := by exact_mod_cast hp
  rw [inv_pow, inv_mul_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast hi.2

def SmallFrame.sectionSum (h : SmallFrame n X k) (hn : Tendsto n U atTop) :
    Seq (Slots Eight I) :=
  Ultra.Seq.mk (H := Slots Eight I) (fun i => fourthSum (n i) (X i)) (by
    apply Controlled.of_bound (C := √(k:ℝ))
    filter_upwards [h,h.count hn] with i hi hc
    exact Real.le_sqrt_of_sq_le ((hi.1.fourth_bound _).trans hc))

lemma SmallFrame.contracted (h : SmallFrame n X k)
    (q : Bool ⊕ B ≃ Bool × A) (H : Seq (Slots Bool I))
    (hH : Primitive (image H)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in U, (∑ l, ‖contract (glue q (I i)) (H.val i)
      (copies (Equiv.refl (Bool × A)) (X i l))‖^2) ≤
      ‖H.val i‖^2 + Fintype.card (L i) * δ^2 := by
  let c := (q (.inl false)).2
  by_cases hm : ∀ b, (q (.inl b)).2 = c
  · filter_upwards [h] with i hi
    exact (hi.1.matched q c hm _).trans (le_add_of_nonneg_right (by positivity))
  have hp : ∃ b, pl q (fun t => t.2 = c) b := ⟨false,rfl⟩
  filter_upwards [h,hH.weak (pl q (fun t => t.2 = c)) hp (not_forall.mp hm) δ hδ] with i hi hw
  exact (hi.1.crossed q c _ hδ.le hw).trans (le_add_of_nonneg_left (sq_nonneg _))

end Tensor
end Subthree.Frob
