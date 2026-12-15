import Subthree.ResolvedProduct

/-! Choose both projections before testing the correction against any containing slot set. -/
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

theorem resolve_entry (ha : 0 ≤ a) (hn : 0 < N) (hl : 1 ≤ L₀)
    (hm : (univ : Finset A).card ≠ 1) (hx : Envelope μ x G)
    (hs : B.card = 1 → u = x ∧ energy μ x ≤ a*N)
    (ht : B.card ≠ 1 → u = 0) :
    ∃ Q P : Matrix I I ℝ, Correction μ x Q P G a N L₀ ∧
      Resolved μ B (fun i => x i + correction μ Q P x i)
        (fun i => u i + correction μ Q P x i) N L₀ (codePrice a G) := by
  have he (Q P : Matrix I I ℝ) : (fun i => x i + correction μ Q P x i) =
      refined μ Q P x := by
    funext i
    rw [correction,add_sub_cancel]
  by_cases hb : B.card = 1
  · have hB : B ≠ univ := by rintro rfl; exact hm hb
    obtain ⟨hu,hh⟩ := hs hb
    obtain ⟨Q,P,hc,hr⟩ := resolved_singleton hb hB hn (zero_lt_one.trans_le hl) hx hh
    refine ⟨Q,P,hc,?_⟩
    rw [he,hu]
    exact hr
  · obtain ⟨Q,P,hc,hr⟩ := resolved_product ha hn hl hb hx
    refine ⟨Q,P,hc,?_⟩
    rw [he,ht hb]
    simpa only [Pi.zero_apply,zero_add] using hr

end Slots

end Subthree.Frob
