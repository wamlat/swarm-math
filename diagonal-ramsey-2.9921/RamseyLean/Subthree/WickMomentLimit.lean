import Subthree.WickScalarMoment

/-! Moment formula for the scalar Gram entry at every positive order, before choosing a limiting variance law. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}
variable {I W : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (W i)]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {h : HasMoments μ x}
  {v z : Seq (Slots Bool I)} {M c : ℝ}
open Cells

open Cells.Level
variable {p : ℕ → Level W} {b : ℝ}

def gramLimit (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i)) (k : ℕ) :=
  limit fun i => gramMoment (μ i) (x i) k

include h in
lemma gram_converges (k : ℕ) :
    Tendsto (fun i => gramMoment (μ i) (x i) k) U (𝓝 (gramLimit μ x k)) := by
  have he := actual_square (Fin k) h
  rw [Fintype.card_fin] at he
  exact (of_limit he).converges

theorem moment_limit (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (hd : Diffuse μ x) (hp : Gaussian h p) :
    Tendsto (fun l => (Fintype.card (Matching A) : ℝ) *
      ((p l).law μ).avg (fun a d => (variance h (p l) a d)^(Fintype.card A / 2)))
      atTop (𝓝 (gramLimit μ x (Fintype.card A))) := by
  have he := (hp.predict A (Mask.unit W)).norm.pow 2
  simp_rw [predicted_square A h hd] at he
  rw [gramLimit,limit_eq (actual_square A h)]
  exact he

theorem odd_limit {k : ℕ} (hk : Odd k) (hd : Diffuse μ x) (hp : Gaussian h p) :
    gramLimit μ x k = 0 := by
  have hn : NeZero k := ⟨by obtain ⟨j,hj⟩ := hk; omega⟩
  have he := moment_limit (Fin k) hd hp
  have := empty_odd (A := Fin k) (by rwa [Fintype.card_fin])
  simp only [Fintype.card_of_isEmpty,Nat.cast_zero,zero_mul,Fintype.card_fin] at he
  exact tendsto_nhds_unique he tendsto_const_nhds


end Wick

end Subthree.Frob
