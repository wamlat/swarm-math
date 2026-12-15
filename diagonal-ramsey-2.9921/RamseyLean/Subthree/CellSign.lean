import Subthree.CellResidual

/-! One additional Boolean observation measures the full first absolute prediction error of any test direction. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Cells
variable {W I J : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b c M : ℝ}

namespace Level
variable {P Q R : Level W}

def pred (P : Level W) (h : HasMoments μ x) (z : Seq (Cols I)) (i : ℕ) (w : W i) :=
  ⟪Ultra.image z,P.value h (P.tag i w)⟫

def err (P : Level W) (h : HasMoments μ x) (z : Seq (Cols I)) (i : ℕ) (w : W i) :=
  ⟪z.val i,x i w⟫ - P.pred h z i w

omit [∀ i, Fintype (W i)] in
lemma signs (P : Level W) (f : ∀ i, W i → ℝ) :
    ∃ (Q : Level W) (t : Q.Label → P.Label) (g : Q.Label → ℝ),
      (∀ i w, t (Q.tag i w) = P.tag i w) ∧ (∀ a, |g a| = 1) ∧
      (∀ i w, g (Q.tag i w) = Observe.signOf (f i w)) := by
  let Q : Level W := { Label := P.Label × Bool
                       tag := fun i w => (P.tag i w,decide (0 ≤ f i w)) }
  refine ⟨Q,Prod.fst,fun a => if (Prod.snd a : Bool) then 1 else -1,
    fun _ _ => rfl,fun a => ?_,fun i w => ?_⟩
  · dsimp only
    split <;> norm_num
  simp only [Q,decide_eq_true_eq,Observe.signOf]

theorem absolute (P : Level W) (h : HasMoments μ x) (z : Seq (Cols I))
    (hb : ∀ Q : Level W, Q.energy h ≤ b) :
    ∃ e, Tendsto (fun i => (μ i).mean fun w => |P.err h z i w|) U (𝓝 e) ∧
      e^2 ≤ ‖Ultra.image z‖^2 * (b - P.energy h) := by
  obtain ⟨Q,t,g,ht,hg,hf⟩ := P.signs (P.err h z)
  let Z := fun a => g a • z
  have hz (a) : ‖Ultra.image (Z a)‖ ≤ ‖Ultra.image z‖ := by
    rw [show Z a = g a • z from rfl,Ultra.image_smul,norm_smul,Real.norm_eq_abs,hg,one_mul]
  refine ⟨_,?_,(residual_sq h ht Z hz).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub (hb Q) le_rfl) (sq_nonneg _))⟩
  apply (residual_lim h ht Z).congr'
  apply Eventually.of_forall
  intro i
  apply congrArg (μ i).mean
  funext w
  change ⟪g (Q.tag i w) • z.val i,x i w⟫ -
    ⟪Ultra.image (g (Q.tag i w) • z),P.value h (P.tag i w)⟫ = _
  rw [Ultra.image_smul,real_inner_smul_left,real_inner_smul_left,← mul_sub,hf]
  exact Observe.sign_abs _


end Level

end Cells

end Subthree.Frob
