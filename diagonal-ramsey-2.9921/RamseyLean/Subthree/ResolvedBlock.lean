import Subthree.AdjustmentCode

/-! Record the output and the table entry separately when a block has been processed. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

open Residual.Localize
variable {P Q : Matrix I I ℝ}

variable [DecidableEq I]

variable {A : Type} [Fintype A] {B : Finset A}

structure Resolved (μ : Weights W) (B : Finset A) (x u : W → Vec I) (N L₀ a : ℝ) : Prop where
  centered : Centered μ x
  variance : B ≠ univ → Variance μ x (L₀/N)
  code : B ≠ univ → Code μ u (discount L₀ B) N L₀ a
  full : B = univ → ∀ i j, u i = u j

omit [DecidableEq I] in
lemma Resolved.mono (h : Resolved μ B x u N L₀ a) (hab : a ≤ b) (hn : 0 ≤ N) :
    Resolved μ B x u N L₀ b :=
  ⟨h.centered,h.variance,fun e => (h.code e).mono hab hn,h.full⟩

def codePrice (a : ℝ) (G : ℕ → ℝ) := max a (devEnvelope G 2)

lemma resolved_singleton (hb : B.card = 1) (hnB : B ≠ univ) (hn : 0 < N)
    (hl : 0 < L₀) (hx : Envelope μ x G) (he : energy μ x ≤ a*N) :
    ∃ Q P : Matrix I I ℝ, Correction μ x Q P G a N L₀ ∧
      Resolved μ B (refined μ Q P x) (fun i => x i + correction μ Q P x i)
        N L₀ (codePrice a G) := by
  obtain ⟨Q,hq,hc,hd⟩ := lower_exists hn hl he
  obtain ⟨P,hp,_,hv⟩ := upper_exists hn hl (hx.map hq.proj.bound)
  refine ⟨Q,P,⟨hx,hq,hp⟩,trim_centered _ _ _,fun _ => hv,fun _ => ?_,
    fun e => (hnB e).elim⟩
  simp only [discount,hb,ite_true,correction,add_sub_cancel]
  exact (singleton_code hc hd hp.proj he).mono (le_max_left _ _) hn.le

end Slots

end Subthree.Frob
