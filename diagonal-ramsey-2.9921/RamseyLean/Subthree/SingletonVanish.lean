import Subthree.TensorPull

/-! The directional covariance hypothesis removes every singleton
factor. Consequently every weighted two-slot moment is primitive. -/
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

open Overlaps
variable {W : ℕ → Type} [∀ i, Fintype (W i)]
  (μ : ∀ i, Weights (W i)) (T : ∀ i, W i → Vec (I i))

variable {μ T} (h : HasMoments μ T)

def pullSeq (e : ∀ i, I i ≃ J i) (z : Seq (Cols J)) : Seq (Cols I) :=
  Ultra.Seq.mk (H := Cols I) (fun i => pull (e i) (z.val i)) (by
    apply of_limit
    simp only [pull_norm]
    exact image_norm z)

lemma Diffuse.singleton (hd : Diffuse μ T) (ha : Fintype.card A = 1)
    (z : Seq (Slots A I)) : second μ (rowPower A T) z = 0 := by
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp ha
  let e (i : ℕ) := (Equiv.funUnique A (I i)).symm
  let x := pullSeq (I := I) (J := fun i => A → I i) e z
  refine Eq.trans ?_ (hd x)
  apply congrArg limit
  funext i
  apply congrArg (μ i).mean
  funext w
  change ⟪z.val i,word (fun _ : A => T i w)⟫^2 = ⟪pull (e i) (z.val i),T i w⟫^2
  rw [← pull_inner (e i),pull_one]

lemma Diffuse.mass_zero (hd : Diffuse μ T) (ha : Fintype.card A = 1) (f : Mask W) :
    image (mass A h f) = 0 := by
  apply ext_inner_left ℝ
  intro x
  obtain ⟨z,rfl⟩ := representative x
  rw [inner_zero_right]
  exact ((h.rows A).zero_iff z).mp (hd.singleton ha z) f

lemma Diffuse.pair (hd : Diffuse μ T) (ha : Fintype.card A = 2) (f : Mask W) :
    Primitive (image (mass A h f)) := by
  intro B C _ _ _ _ _ _ e x y
  have hc := Fintype.card_congr e
  rw [Fintype.card_sum, ha] at hc
  have hb := Fintype.card_pos (α := B)
  have hd' := Fintype.card_pos (α := C)
  rw [real_inner_comm]
  exact split_zero h e x y f (.inl (hd.singleton (by omega) x))

end Tensor
end Subthree.Frob
