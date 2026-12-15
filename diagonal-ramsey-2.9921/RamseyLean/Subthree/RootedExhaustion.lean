import Subthree.RootedInduction

/-! The rooted primitive blocks exhaust all labelled tensors. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable {a : A} {z : Space (Slots A I)}

lemma Misses.perp (h : Misses a z) (n : ℕ) : Perp a z n := by
  induction n with
  | zero =>
    intro B C _ _ _ _ e hc he
    obtain ⟨b,_⟩ := he
    have : Nonempty B := ⟨b⟩
    have := Fintype.card_pos (α := B)
    omega
  | succ n ih =>
    intro B C _ _ _ _ e hc he x y
    let F := (attachRight e y).lift
    obtain ⟨u,hu⟩ := representative (F.adjoint z)
    have hp : Primitive (image u) := hu.symm ▸ ih.primitive e hc he y
    have hh := h.test e he u y hp
    rw [← attach_right,← ContinuousLinearMap.adjoint_inner_left,hu] at hh
    rw [← attach_right,← ContinuousLinearMap.adjoint_inner_left,inner_self_eq_zero.mp hh,
      inner_zero_left]

def emptyTensor (I : ℕ → Type) [∀ i, Fintype (I i)] : Seq (Slots Empty I) :=
  Ultra.Seq.mk (H := Slots Empty I) (fun _ => Tensor.vec fun _ => 1) (by
    apply of_limit (x := 1)
    have hh (i : ℕ) : ‖(Tensor.vec (fun _ : Empty → I i => (1:ℝ)))‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      simp [squares,Tensor.vec]
    simp only [hh]
    exact tendsto_const_nhds)

lemma product_empty (x : Seq (Slots A I)) :
    combine (Equiv.sumEmpty A Empty) x (emptyTensor I) = x := by
  apply Ultra.Seq.ext
  intro i
  ext t u
  cases u
  exact mul_one _

theorem Misses.zero (h : Misses a z) : z = 0 := by
  obtain ⟨x,hx⟩ := representative z
  have hh := h.perp _ A Empty (Equiv.sumEmpty A Empty) le_rfl ⟨a,rfl⟩ x (emptyTensor I)
  rw [product_empty,hx] at hh
  exact inner_self_eq_zero.mp hh

end Subthree.Frob.Tensor.Rooted
