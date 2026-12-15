import Subthree.RootedArrays

/-! Every labelled rectangular tensor moment satisfies the projection identity. -/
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
variable (X Y : Side μ I A) (e : B ⊕ C ≃ A) (T S : Event W) (P : Level W)

def Side.left (e : B ⊕ C ≃ A) := X.take fun b => e (.inl b)

def Side.right (e : B ⊕ C ≃ A) := X.take fun c => e (.inr c)

lemma Side.resolves_mass :
    resolves e (X.mass T) μ (tensors (X.left e).X) (cut T (tensors (X.right e).X)) := by
  intro z t
  apply (X.full.test (combine e z t) (Cells.indicator T)).congr'
  filter_upwards with i
  apply congrArg (μ i).mean
  funext w
  change mark T i w * ⟪box (glue e (I i)) (z.val i) (t.val i),word (X.X i w)⟫ =
    ⟪z.val i,word (fun b => X.X i w (e (.inl b)))⟫ *
    ⟪t.val i,mark T i w • word (fun c => X.X i w (e (.inr c)))⟫
  rw [word_split e,box_inner,real_inner_smul_right,mul_left_comm]

def Side.predicted := term e (X.left e).full (cut_moments (X.right e).full T) P

theorem Side.predicted_limit :
    Tendsto (X.predicted e T) atTop (𝓝 (proj e (X.mass T))) :=
  resolution e _ _ (X.resolves_mass e T)

lemma Side.predicted_eq {f : P.Label → ℝ} (hf : visible T P f) :
    X.predicted e T P = joint (uniformSplit e I) (P.law μ)
      ((X.left e).core P) (fun a => f a • (X.right e).value P a) := by
  unfold predicted term
  rw [funext (cut_value (X.right e).full T P hf)]
  rfl

end Subthree.Frob.Tensor.Rooted
