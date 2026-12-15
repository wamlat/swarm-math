import Subthree.SumInformation

/-! Split the original pairing into a predictable part and a coupling error. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

open Ent Observe
variable {x y : W → Vec I} {f : W → ℝ} {n m : ℕ}

variable {σ : Weights (Fin n → W)} {R₀ : Matrix (Fin n → W) (Fin n → W) ℝ}
  {C : ℝ}

lemma posterior_inner (h : Balanced μ R) (x y : W → Vec I) :
    μ.mean (fun i => ⟪predicted h x i,y i⟫) =
      (coupling h).mean (fun p => ⟪x p.2,y p.1⟫) := by
  rw [← posterior_joint h (fun i j => ⟪x j,y i⟫)]
  apply congrArg μ.mean
  funext i
  rw [real_inner_comm,predicted,mean_test]
  exact congrArg (posterior h i).mean (funext fun j => real_inner_comm _ _)

lemma coupling_second (h : Balanced μ R) (f : W → ℝ) :
    (coupling h).mean (fun p => f p.2) = μ.mean f :=
  (posterior_joint h (fun _ => f)).symm.trans (posterior_mean h f)

lemma pair_identity (h : Balanced μ R) (x y : W → Vec I) :
    μ.mean (fun i => ⟪x i,y i⟫) =
      μ.mean (fun i => ⟪predicted h x i,y i⟫) +
      (coupling h).mean (fun p => ⟪x p.2,y p.2-y p.1⟫) := by
  rw [posterior_inner]
  simp only [inner_sub_right,Weights.mean_sub]
  rw [add_sub_cancel,coupling_second h (fun i => ⟪x i,y i⟫)]

lemma energy_nonneg (μ : Weights W) (x : W → Vec I) : 0 ≤ energy μ x :=
  μ.mean_nonneg fun _ => sq_nonneg _

theorem pair_cost (h : Balanced μ R) (x y : W → Vec I) :
    μ.mean (fun i => ⟪x i,y i⟫)^2 ≤
      2*energy μ (predicted h x)*energy μ y + 2*energy μ x*displacement h y := by
  have hp := Residual.Localize.mean_cs μ (predicted h x) y
  have he := Residual.Localize.mean_cs (coupling h) (fun p => x p.2) (fun p => y p.2-y p.1)
  rw [coupling_second h (fun i => ‖x i‖^2)] at he
  rw [pair_identity h]
  unfold energy displacement
  nlinarith only [hp,he,sq_nonneg (μ.mean (fun i => ⟪predicted h x i,y i⟫) -
    (coupling h).mean (fun p => ⟪x p.2,y p.2-y p.1⟫))]


end Coupling

end Subthree.Frob
