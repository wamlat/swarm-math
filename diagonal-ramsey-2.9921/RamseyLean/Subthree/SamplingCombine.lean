import Subthree.SamplingCut

/-! A supported first vertex and its conditional tail in the neighborhood form a supported ordered clique. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

open Averaging ES
variable [DecidableEq V] {C : Colour V} {j : Bool} {S : Finset V}

structure Sample (π₀ : Weights (Fin k → V)) (ρ : Weights V) (C : Colour V)
    (j : Bool) (D : ℝ) : Prop where
  process : Process π₀ ρ D
  supported : ∀ v, 0 < π₀.mass v → OrderedClique C j v ∧ ∀ u, 0 < ρ.mass (v u)

lemma combine (hd : 0 < d) (ha : 0 ≤ a) (ht : Ent.Density θ ρ (log d⁻¹))
    (hs : ∀ x, 0 < θ.mass x → d ≤ mass ρ (C.cut univ j x))
    (hκ : ∀ x, 0 < θ.mass x → Sample (κ x) (cutLaw ρ (C.cut univ j x)) C j a) :
    Sample (branch θ κ) ρ C j (a+log d⁻¹) := by
  refine ⟨prepend (greater_density ht (le_add_of_nonneg_left ha)) (fun x hx =>
    (hκ x hx).process.change (density_cut (hs x hx) hd)),?_⟩
  intro v hv
  obtain ⟨⟨x,w⟩,rfl⟩ := (Residual.Pivot.consEquiv V k).surjective v
  change 0 < (branch θ κ).mass (Observe.cons x w) at hv
  rw [branch_mass] at hv
  have hx := pos_of_mul_pos_left hv ((κ x).nonneg w)
  have hw := pos_of_mul_pos_right hv (θ.nonneg x)
  obtain ⟨hc,hm⟩ := (hκ x hx).supported w hw
  change OrderedClique C j (Observe.cons x w) ∧ ∀ u, 0 < ρ.mass (Observe.cons x w u)
  refine ⟨(ordered_cons _ _ _ _).mpr ⟨hc,fun u =>
    (mem_filter.mp (cut_mem (hd.trans_le (hs x hx)) (hm u))).2⟩,?_⟩
  intro u
  cases u using Fin.cases
  · exact density_support ht _ hx
  next t => exact (cut_law ρ _).ac _ (hm t)


end Sampling

end Subthree
