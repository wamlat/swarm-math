import Subthree.RootedRectangle

/-! Cell versions of the mixed moment and its connected contribution. -/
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

def momentCell (a b : P.Label) := ⟪X.value P a,Y.value P b⟫

def cumulantCell (a b : P.Label) := ⟪X.core P a,Y.core P b⟫

def contribution (a b : P.Label) :=
  cumulantCell (X.left e) (Y.left e) P a b * momentCell (X.right e) (Y.right e) P a b

lemma term_rectangle {f g : P.Label → ℝ} (hf : visible T P f) (hg : visible S P g) :
    ⟪X.predicted e T P,Y.predicted e S P⟫ =
      rectangle μ T S P (contribution X Y e P) := by
  rw [X.predicted_eq e T P hf,Y.predicted_eq e S P hg,joint_inner,
    rectangle_visible T S P hf hg]
  apply congrArg (P.law μ).mean
  funext a
  apply congrArg (P.law μ).mean
  funext b
  rw [real_inner_smul_left,real_inner_smul_right,contribution,cumulantCell,momentCell]
  ring

theorem contribution_lim :
    Tendsto (fun Q => rectangle μ T S Q (contribution X Y e Q)) atTop
      (𝓝 ⟪proj e (X.mass T),Y.mass S⟫) := by
  have hh := (X.predicted_limit e T).inner (𝕜 := ℝ) (Y.predicted_limit e S)
  rw [real_inner_comm,proj_test _ _ (proj_mem _ _),real_inner_comm] at hh
  apply hh.congr'
  filter_upwards [eventually_visible T,eventually_visible S] with Q hT hS
  obtain ⟨f,hf⟩ := hT
  obtain ⟨g,hg⟩ := hS
  exact term_rectangle X Y e T S Q hf hg

end Subthree.Frob.Tensor.Rooted
