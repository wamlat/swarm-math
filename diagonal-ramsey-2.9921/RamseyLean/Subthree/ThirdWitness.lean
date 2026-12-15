import Subthree.PairThird

/-! Restore the third slot and state the projected kernel gain symmetrically in the other two slots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

def Witness (μ : Weights W) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K)
    (F : Matrix I I ℝ) (G : Matrix J J ℝ) (n C ε : ℝ) :=
  ∃ P Q, SmallRange μ x F P n C ∧ SmallRange μ y G Q n C ∧
    ε < n*triple μ z (projectRows P x) (projectRows Q y)

lemma triple_flip (μ : Weights W) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K) :
    triple μ z x y = triple μ z y x := by
  simp only [triple,mul_comm (kernel x _ _) (kernel y _ _)]

lemma Witness.flip (hs : Witness μ x y z F G n C ε) : Witness μ y x z G F n C ε := by
  obtain ⟨P,Q,hp,hq,he⟩ := hs
  exact ⟨Q,P,hq,hp,by rw [triple_flip]; exact he⟩

lemma Witness.nested (hs : Witness μ x y z F G n C ε) (hf : P*F = F) (hg : Q*G = G) :
    Witness μ x y z P Q n C ε := by
  obtain ⟨_,_,hp,hq,he⟩ := hs
  exact ⟨_,_,hp.nested hf,hq.nested hg,he⟩

lemma Wins.witness {H : Matrix K K ℝ} (hn : 0 < n) (hf : IsProj F) (hg : IsProj G)
    (hh : IsProj H)
    (hs : Wins μ x y (family μ n (projectRows F x) (projectRows G y) (projectRows H z))
      F G n C ε) : Witness μ x y z F G n C ε := by
  obtain ⟨P,Q,hp,hq,he⟩ := hs
  have hr := restore hn hp.proj hq.proj hh he
  rw [project_nested hf hp.proj hp.sub,project_nested hg hq.proj hq.sub,triple_flip] at hr
  exact ⟨P,Q,hp,hq,hr⟩


end Localize

end Residual

end Subthree.Frob
