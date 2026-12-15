import Subthree.BoundedSections
import Mathlib.Analysis.InnerProductSpace.Completion

/-! The Hilbert space of sequences modulo ultralimit distance zero.
The finite spaces are allowed to have seminorms. -/
noncomputable section
namespace Subthree.Ultra
open Real Filter Finset
open scoped Topology RealInnerProductSpace

variable {H : ℕ → Type} [∀ n, SeminormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℝ (H n)]

namespace Seq

instance semi : SeminormedAddCommGroup (Seq H) :=
  letI := core H
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

instance ip : InnerProductSpace ℝ (Seq H) := InnerProductSpace.ofCore (core H)

lemma inner_limit (x y : Seq H) :
    Tendsto (fun i => ⟪x.val i,y.val i⟫) U (𝓝 ⟪x,y⟫) := pairing_limit x y

lemma norm_limit (x : Seq H) : Tendsto (fun i => ‖x.val i‖) U (𝓝 ‖x‖) := by
  have h := (x.inner_limit x).sqrt
  simpa only [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] using h

lemma dist_limit (x y : Seq H) :
    Tendsto (fun i => dist (x.val i) (y.val i)) U (𝓝 (dist x y)) := by
  simp only [dist_eq_norm]
  exact norm_limit (x-y)

end Seq

abbrev Space (H : ℕ → Type) [∀ n, SeminormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℝ (H n)] := SeparationQuotient (Seq H)

def image (x : Seq H) : Space H := SeparationQuotient.mk x

lemma representative (v : Space H) : ∃ x : Seq H, image x = v :=
  Quotient.inductionOn v fun x => ⟨x,rfl⟩

lemma image_inner (x y : Seq H) :
    Tendsto (fun i => ⟪x.val i,y.val i⟫) U (𝓝 ⟪image x,image y⟫) := Seq.inner_limit x y

lemma image_norm (x : Seq H) :
    Tendsto (fun i => ‖x.val i‖) U (𝓝 ‖image x‖) := Seq.norm_limit x

lemma image_dist (x y : Seq H) :
    Tendsto (fun i => dist (x.val i) (y.val i)) U (𝓝 (dist (image x) (image y))) :=
  Seq.dist_limit x y

lemma image_eq (x y : Seq H) :
    image x = image y ↔ Tendsto (fun i => dist (x.val i) (y.val i)) U (𝓝 0) := by
  constructor
  · intro h; simpa only [h,dist_self] using image_dist x y
  intro h
  exact dist_eq_zero.mp (tendsto_nhds_unique (image_dist x y) h)

lemma image_zero (x : Seq H) :
    image x = 0 ↔ Tendsto (fun i => ‖x.val i‖) U (𝓝 0) := by
  constructor
  · intro h; simpa only [h,norm_zero] using image_norm x
  intro h
  exact norm_eq_zero.mp (tendsto_nhds_unique (image_norm x) h)

def quotient (H : ℕ → Type) [∀ n, SeminormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℝ (H n)] : Seq H →ₗ[ℝ] Space H where
  toFun := image
  map_add' := SeparationQuotient.mk_add
  map_smul' r x := SeparationQuotient.mk_smul r x

end Subthree.Ultra
