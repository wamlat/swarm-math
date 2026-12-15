import Subthree.DiagonalSpace

/-! Uniformly bounded operators induce continuous linear maps on the
limiting spaces. Adjoint identities pass through the quotient. -/
noncomputable section
namespace Subthree.Ultra
open Real Filter Finset
open scoped Topology RealInnerProductSpace

variable {H : ℕ → Type} [∀ n, SeminormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℝ (H n)]
variable {K : ℕ → Type} [∀ n, SeminormedAddCommGroup (K n)]
  [∀ n, InnerProductSpace ℝ (K n)]

lemma Seq.ext {x y : Seq H} (h : ∀ i, x.val i = y.val i) : x = y :=
  Subtype.ext (a1 := (show ↥(sections H) from x)) (a2 := (show ↥(sections H) from y))
    (funext h)

structure Maps (H K : ℕ → Type) [∀ i, SeminormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℝ (H i)] [∀ i, SeminormedAddCommGroup (K i)]
    [∀ i, InnerProductSpace ℝ (K i)] where
  A : ∀ i, H i →ₗ[ℝ] K i
  C : ℝ
  nn : 0 ≤ C
  bound : ∀ᶠ i in U, ∀ v, ‖A i v‖ ≤ C * ‖v‖

namespace Maps
variable (T : Maps H K)

lemma acts (x : Seq H) : Controlled (fun i => T.A i (x.val i)) := by
  obtain ⟨b,hb⟩ := x.controlled.bound
  apply Controlled.of_bound (C := T.C*b)
  filter_upwards [T.bound,hb] with i hi hx
  exact (hi _).trans (mul_le_mul_of_nonneg_left hx T.nn)

def sectionMap : Seq H →ₗ[ℝ] Seq K where
  toFun x := Seq.mk _ (T.acts x)
  map_add' x y := Seq.ext fun i => (T.A i).map_add (x.val i) (y.val i)
  map_smul' r x := Seq.ext fun i => (T.A i).map_smul r (x.val i)

lemma section_val (x : Seq H) (i : ℕ) : (T.sectionMap x).val i = T.A i (x.val i) := rfl

lemma section_le (x : Seq H) : ‖T.sectionMap x‖ ≤ T.C * ‖x‖ :=
  le_of_tendsto_of_tendsto (Seq.norm_limit (T.sectionMap x))
    ((Seq.norm_limit x).const_mul T.C) (T.bound.mono fun i hi => hi (x.val i))

lemma uniform : UniformContinuous T.sectionMap :=
  (T.sectionMap.mkContinuous T.C T.section_le).uniformContinuous

lemma lifted_image (x : Seq H) :
    SeparationQuotient.map T.sectionMap (image x) = image (T.sectionMap x) :=
  SeparationQuotient.map_mk T.uniform _

def linear : Space H →ₗ[ℝ] Space K where
  toFun := SeparationQuotient.map T.sectionMap
  map_add' x y := by
    obtain ⟨a,rfl⟩ := representative x
    obtain ⟨b,rfl⟩ := representative y
    change SeparationQuotient.map T.sectionMap (image (a+b)) = _
    rw [lifted_image,lifted_image,lifted_image,map_add]
    rfl
  map_smul' r x := by
    obtain ⟨a,rfl⟩ := representative x
    change SeparationQuotient.map T.sectionMap (image (r • a)) = _
    rw [lifted_image,lifted_image,map_smul]
    rfl

lemma bound_limit (x : Space H) : ‖T.linear x‖ ≤ T.C * ‖x‖ := by
  obtain ⟨a,rfl⟩ := representative x
  change ‖SeparationQuotient.map T.sectionMap (image a)‖ ≤ _
  rw [lifted_image]
  exact T.section_le a

def lift : Space H →L[ℝ] Space K :=
  T.linear.mkContinuous T.C T.bound_limit

lemma lift_image (x : Seq H) : T.lift (image x) = image (T.sectionMap x) :=
  T.lifted_image x

lemma lift_norm : ‖T.lift‖ ≤ T.C :=
  T.linear.mkContinuous_norm_le T.nn T.bound_limit

theorem adjoints (S : Maps K H) (ha : ∀ᶠ i in U, ∀ (x : H i) (y : K i),
    ⟪T.A i x,y⟫ = ⟪x,S.A i y⟫) (v : Space H) (w : Space K) :
    ⟪T.lift v,w⟫ = ⟪v,S.lift w⟫ := by
  obtain ⟨x,rfl⟩ := representative v
  obtain ⟨y,rfl⟩ := representative w
  rw [lift_image,lift_image]
  apply tendsto_nhds_unique _ (image_inner x (S.sectionMap y))
  exact (image_inner (T.sectionMap x) y).congr'
    (ha.mono fun i hi => hi (x.val i) (y.val i))

end Maps
end Subthree.Ultra
