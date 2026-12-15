import Subthree.RootedTableConvergence

/-! Projecting the cell means cannot increase the squared norm of their covariance. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable {P Q L : Level W} {t : Q.Label → P.Label} {a b c d M N ε : ℝ}

omit [DecidableEq B] in
lemma self_test (ρ : Weights B) (u v : B → Rows I) :
    ⟪self ρ u,self ρ v⟫ = ρ.avg fun a b => ⟪u a,v b⟫^2 := by
  simp only [self,joint_inner,Weights.avg_rows,pow_two]

omit [DecidableEq B] in
lemma self_projected (ρ : Weights B) (u : B → Space (Slots A I)) :
    ‖self ρ (fun a => prim A I (u a))‖^2 ≤ ‖self ρ u‖^2 := by
  let v := fun a => prim A I (u a)
  have he : ‖self ρ v‖^2 = ⟪self ρ v,self ρ u⟫ := by
    rw [← real_inner_self_eq_norm_sq,self_test,self_test]
    apply congrArg ρ.avg
    funext a b
    congr 1
    rw [real_inner_comm,real_inner_comm (u b)]
    exact prim_test (u b) (prim_member _)
  have hh := norm_sub_sq_real (self ρ v) (self ρ u)
  change ‖self ρ v‖^2 ≤ _
  linarith only [hh,he,sq_nonneg ‖self ρ v - self ρ u‖]

lemma paired_bound (P : Level W) (u v : P.Label → Rows I) :
    square μ P (fun a b => ⟪u a,v b⟫) ≤ ‖self (P.law μ) u‖^2 + ‖self (P.law μ) v‖^2 := by
  rw [square,← self_test]
  have hh := norm_sub_sq_real (self (P.law μ) u) (self (P.law μ) v)
  linarith only [hh,sq_nonneg ‖self (P.law μ) u - self (P.law μ) v‖,
    sq_nonneg ‖self (P.law μ) u‖,sq_nonneg ‖self (P.law μ) v‖]

end Subthree.Frob.Tensor.Rooted
