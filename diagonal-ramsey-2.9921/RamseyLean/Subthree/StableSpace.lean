import Subthree.GramClip

/-! Use the ordinary Frobenius norm on matrices already divided by
the power n. A uniform bound c on the original operator norm thus
corresponds to the bound c/n here. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma Op.add {A B : Matrix I J ℝ} {a b : ℝ} (ha : Op A a) (hb : Op B b) :
    Op (A+B) (a+b) := by
  intro _ _ X
  rw [Matrix.add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha X) (hb X))

lemma Op.smul {A : Matrix I J ℝ} {a : ℝ} (ha : Op A a) (r : ℝ) :
    Op (r • A) (|r| * a) := by
  intro _ _ X
  rw [Matrix.smul_mul,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha X) (abs_nonneg _)

end Subthree.Frob
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

abbrev Mats (I J : ℕ → Type) (i : ℕ) := Matrix (I i) (J i) ℝ

def ops (n : ℕ → ℕ) (I J : ℕ → Type) [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] :
    Submodule ℝ (Space (Mats I J)) where
  carrier := {v | ∃ c : ℝ, 0 ≤ c ∧ HasRep (fun i A => Op A (c/(n i:ℝ))) v}
  zero_mem' := by
    refine ⟨0,le_rfl,0,rfl,Eventually.of_forall fun i => ?_⟩
    intro _ _ X
    rw [Seq.zero_val,Matrix.zero_mul,norm_zero,zero_div,zero_mul]
  add_mem' := by
    rintro _ _ ⟨c,hc,x,rfl,hx⟩ ⟨d,hd,y,rfl,hy⟩
    refine ⟨c+d,add_nonneg hc hd,x+y,rfl,?_⟩
    filter_upwards [hx,hy] with i hi hj
    rw [Seq.add_val,add_div]
    exact Op.add hi hj
  smul_mem' := by
    rintro r _ ⟨c,hc,x,rfl,hx⟩
    refine ⟨|r| * c,mul_nonneg (abs_nonneg _) hc,r • x,rfl,?_⟩
    filter_upwards [hx] with i hi
    rw [Seq.smul_val,mul_div_assoc]
    exact Op.smul hi r

def stable (n : ℕ → ℕ) (I J : ℕ → Type) [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] :=
  (ops n I J).topologicalClosure

instance complete_stable : CompleteSpace ↥(stable n I J) :=
  (ops n I J).isClosed_topologicalClosure.completeSpace_coe

def project (n : ℕ → ℕ) : Space (Mats I J) →L[ℝ] Space (Mats I J) :=
  (stable n I J).starProjection

lemma project_fixed {v : Space (Mats I J)} : project n v = v ↔ v ∈ stable n I J :=
  Submodule.starProjection_eq_self_iff

lemma project_ops {v : Space (Mats I J)} (h : v ∈ ops n I J) : project n v = v :=
  project_fixed.mpr ((ops n I J).le_topologicalClosure h)

lemma project_inner (v w : Space (Mats I J)) :
    ⟪project n v,w⟫ = ⟪v,project n w⟫ :=
  (stable n I J).inner_starProjection_left_eq_right _ _

lemma project_zero {v : Space (Mats I J)}
    (h : ∀ w ∈ ops n I J, ⟪w,v⟫ = 0) : project n v = 0 := by
  have hv : v ∈ (stable n I J)ᗮ := by
    rw [stable,Submodule.orthogonal_closure,Submodule.mem_orthogonal]
    exact h
  rw [project,Submodule.starProjection_apply,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hv,Submodule.coe_zero]

end Subthree.Frob
