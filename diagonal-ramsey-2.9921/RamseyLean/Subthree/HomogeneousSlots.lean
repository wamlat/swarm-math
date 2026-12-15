import Subthree.SlotSuppression

/-! A single array occupies every slot. Square-root growth of its
Gram norms makes all primitive evaluations of order at least three vanish. -/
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

def same (A : Type) (T : ∀ i, W i → Vec (I i)) (i : ℕ) (w : W i) (_ : A) := T i w

abbrev rowPower (A : Type) [Fintype A] (T : ∀ i, W i → Vec (I i)) :=
  tensors (same A T)

def NoPrimitive (k : ℕ) :=
  ∀ (A : Type) [Fintype A] [DecidableEq A], 3 ≤ Fintype.card A → Fintype.card A ≤ k →
    Vanish μ (same A T)

variable {μ T}

lemma HasMoments.rows (h : HasMoments μ T) (A : Type) [Fintype A] [DecidableEq A] :
    HasMoments μ (rowPower A T) := by
  intro s
  have he (i : ℕ) :
      gramMoment (μ i) (rowPower A T i) (2*s) = gramMoment (μ i) (T i) (2*(s*Fintype.card A)) := by
    simp only [gramMoment,Weights.avg,kernel,rowPower,tensors,word_inner,same,prod_const,card_univ,← pow_mul]
    rw [mul_comm (Fintype.card A),mul_assoc]
  simp_rw [he]
  exact h _

theorem subgaussian_slots (h : HasMoments μ T) (hg : Growth μ T 1) (k : ℕ) :
    NoPrimitive μ T k := by
  intro A _ _ ha _
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  apply slot_suppression (b := fun _ => 1) (fun _ => h) (fun _ => hg)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  have hd : (3:ℝ) ≤ Fintype.card A := by exact_mod_cast ha
  linarith

end Tensor
end Subthree.Frob
