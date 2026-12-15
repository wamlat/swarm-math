import Subthree.TrimLoss

/-! The two difference sets occur earlier in the schedule, so their bounds control the effect of the new deletion. -/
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

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)

open Slots
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty I]
  {S T B C₀ D E : Finset A} {z y : Vec (A → I)}
  {d q t ε δ : ℝ}

variable {m x : Vec (A → I)} {H₀ ξ τ : ℝ}

variable {R₀ : Finset (Finset A)} {j : ℕ}

variable (h : Ready x m n H₀ a δ ε) (hz : Stage x m z n H₀ a δ ε R₀ j)
  (hy : Deletion S z y a)

include h hy

lemma step_bound (hr : Schedule R₀) (hs : S ∈ R₀) (hm : ∀ T ∈ R₀, T.card ≤ S.card)
    (hh : Stage x m z n H₀ a δ ε (R₀.erase S) j)
    (ht : T ∈ R₀) : Op (cut T y) (cap a (j+1)) := by
  have ha := h.size.trans_le h.cutoff
  have hb := ha.le.trans (cap_ge ha j)
  intro _ _ X
  by_cases he : T = S
  · subst T
    exact Op.weaken hy.cap (cap_ge ha _) X
  have hc : ¬Compatible S T → Op (cut (S \ T) z) (cap a j) ∧ Op (cut (T \ S) z) (cap a j) := by
    intro hu
    obtain ⟨h₁,h₂⟩ := hr.differences hs (hm T ht) hu
    exact ⟨hh.bound _ h₁,hh.bound _ h₂⟩
  exact hy.update ha hb (hh.bound T (mem_erase.mpr ⟨he,ht⟩)) hc X

theorem step (hr : Schedule R₀) (hs : S ∈ R₀) (hm : ∀ T ∈ R₀, T.card ≤ S.card)
    (hh : Stage x m z n H₀ a δ ε (R₀.erase S) j) : Stage x m y n H₀ a δ ε R₀ (j+1) :=
  ⟨hy.size.trans hh.length,fun _ ht => step_bound h hy hr hs hm hh ht,
    fun _ ht hu => next_small h hh hy (hr.sub hs) ht hu,
    next_loss h hh hy (hr.sub hs)⟩

end Trim

end Residual

end Subthree.Frob
