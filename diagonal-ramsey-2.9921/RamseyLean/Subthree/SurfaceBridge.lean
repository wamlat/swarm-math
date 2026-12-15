import Subthree.GaussianBridge
import Subthree.SurfaceEqual

/-! An alternative sufficient condition using level set moments.
The active coordinates are indexed in their original order. -/
noncomputable section
namespace Subthree
open Regular Numeric Marginal

namespace Regular.Box
open Set

def SurfaceInput : Prop :=
  ∀ d ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, ∀ (n : ℕ) (y a : Fin n → ℝ),
  Best d t y a → ∀ s : Finset (Fin n), 0 < s.card → (∀ i, i ∈ s ↔ 0 < a i) →
    ∃ τ : ℝ, ∃ S : Surface (take s (fun i => a i/(1+t*a i))) τ,
      S.Conditions ∧ S.Angular

lemma common_of_surface (hc : SurfaceInput) {d t : ℝ} {n : ℕ} {y : Fin n → ℝ}
    (hd : d ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (hy : Maximum d t y)
    (s : Finset (Fin n)) (hs : 0 < s.card) (he : ∀ i, i ∈ s ↔ 0 < y i) :
    ∀ i ∈ s, ∀ j ∈ s, y i = y j := by
  have ha (i : Fin n) : i ∈ s ↔ 0 < coeff t y i := by
    rw [he,coeff,arg,div_pos_iff_of_pos_right (sub_pos.mpr (below hd.1 ht hy.1 i))]
  have hh := hc d hd t ht n y _ (best hd.1 ht hy) s hs ha
  have hu : (fun i => coeff t y i / (1+t*coeff t y i)) = y :=
    funext fun i => tilt (below hd.1 ht hy.1 i)
  rw [hu] at hh
  obtain ⟨τ,S,hM,hA⟩ := hh
  intro i hi j hj
  simpa only [take,Equiv.symm_apply_apply] using
    Surface.equal hM hA (s.equivFin ⟨i,hi⟩) (s.equivFin ⟨j,hj⟩)

theorem of_surface (hc : SurfaceInput) : Balls gammaFamily := by
  intro d hd t ht p s ε hε
  obtain ⟨n,v,hy,hb⟩ := Append.replacement d hd p s ε hε
  obtain ⟨z,hz,hm⟩ := attain hd.1 ht hy
  obtain ⟨m,hm',hk⟩ := peak_of_common gamma_radial hd ht hz (common_of_surface hc hd ht hz)
  exact ⟨m,hm',(added hd.1 ht hε p hy hb).trans (add_le_add_left (hm.trans hk) _)⟩

end Regular.Box

theorem of_surface_tests (fourier : FourierBounds) (surface : Box.SurfaceInput)
    (tests : Tests gammaFamily normalBell)
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (represent : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Represented)
    (uses : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      Uses (build P hp r) cost) : Conclusion :=
  of_rank_tests fourier (Box.of_surface surface) tests build represent uses

end Subthree
