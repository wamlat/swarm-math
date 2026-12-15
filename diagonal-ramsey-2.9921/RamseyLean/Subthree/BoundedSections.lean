import Subthree.Ultralimit

/-! Eventually norm-bounded sections of a sequence of real inner
product spaces. A bound on a set in the ultrafilter is sufficient. -/
noncomputable section
namespace Subthree.Ultra
open Real Filter Finset
open scoped Topology RealInnerProductSpace

variable {H : ℕ → Type} [∀ n, SeminormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℝ (H n)]

def Controlled (x : ∀ i, H i) := Bounded (fun i => ‖x i‖)

omit [∀ n, InnerProductSpace ℝ (H n)] in
lemma Controlled.of_bound {x : ∀ i, H i} {C : ℝ} (h : ∀ᶠ i in U, ‖x i‖ ≤ C) :
    Controlled x :=
  ⟨C,h.mono fun _ hi => by rwa [abs_of_nonneg (norm_nonneg _)]⟩

omit [∀ n, InnerProductSpace ℝ (H n)] in
lemma Controlled.bound {x : ∀ i, H i} (h : Controlled x) :
    ∃ C : ℝ, ∀ᶠ i in U, ‖x i‖ ≤ C := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,hC.mono fun _ hi => (le_abs_self _).trans hi⟩

omit [∀ n, InnerProductSpace ℝ (H n)] in
lemma Controlled.add {x y : ∀ i, H i} (hx : Controlled x) (hy : Controlled y) :
    Controlled (x+y) := by
  obtain ⟨a,ha⟩ := hx.bound
  obtain ⟨b,hb⟩ := hy.bound
  apply Controlled.of_bound (C := a+b)
  filter_upwards [ha,hb] with i h₁ h₂ using (norm_add_le _ _).trans (add_le_add h₁ h₂)

lemma Controlled.smul {x : ∀ i, H i} (hx : Controlled x) (r : ℝ) :
    Controlled (r • x) := by
  obtain ⟨a,ha⟩ := hx.bound
  apply Controlled.of_bound (C := ‖r‖*a)
  filter_upwards [ha] with i hi
  change ‖r • x i‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)

lemma Controlled.inner {x y : ∀ i, H i} (hx : Controlled x) (hy : Controlled y) :
    Bounded (fun i => ⟪x i,y i⟫) := by
  apply (Bounded.mul hx hy).mono
  exact Eventually.of_forall fun i => by
    rw [← Real.norm_eq_abs]
    exact norm_inner_le_norm _ _

def sections (H : ℕ → Type) [∀ n, SeminormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℝ (H n)] : Submodule ℝ (∀ i, H i) where
  carrier := {x | Controlled x}
  zero_mem' := Controlled.of_bound (C := 0) (Eventually.of_forall fun i => by simp)
  add_mem' := fun hx hy => Controlled.add hx hy
  smul_mem' := fun r _ hx => Controlled.smul hx r

def Seq (H : ℕ → Type) [∀ n, SeminormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℝ (H n)] := ↥(sections H)

namespace Seq

instance addGroup : AddCommGroup (Seq H) := inferInstanceAs (AddCommGroup ↥(sections H))
instance module : Module ℝ (Seq H) := inferInstanceAs (Module ℝ ↥(sections H))

def mk (x : ∀ i, H i) (hx : Controlled x) : Seq H :=
  (⟨x,hx⟩ : ↥(sections H))

def val (x : Seq H) : ∀ i, H i := (show ↥(sections H) from x).val

variable (x y : Seq H)

lemma controlled : Controlled x.val := (show ↥(sections H) from x).property

lemma add_val (i : ℕ) : (x+y).val i = x.val i + y.val i := rfl
lemma sub_val (i : ℕ) : (x-y).val i = x.val i - y.val i := rfl
lemma smul_val (r : ℝ) (i : ℕ) : (r • x).val i = r • x.val i := rfl
lemma zero_val (i : ℕ) : (0 : Seq H).val i = 0 := rfl
lemma mk_val (v : ∀ i, H i) (hv : Controlled v) : (mk v hv).val = v := rfl

def pairing (x y : Seq H) := limit fun i => ⟪x.val i,y.val i⟫

lemma pairing_limit :
    Tendsto (fun i => ⟪x.val i,y.val i⟫) U (𝓝 (pairing x y)) :=
  (x.controlled.inner y.controlled).converges

@[instance_reducible]
def core (H : ℕ → Type) [∀ n, SeminormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℝ (H n)] : PreInnerProductSpace.Core ℝ (Seq H) where
  inner := pairing
  conj_inner_symm x y := by
    change pairing y x = pairing x y
    apply limit_eq
    simpa only [real_inner_comm (y.val _) (x.val _)] using pairing_limit x y
  re_inner_nonneg x := by
    change 0 ≤ pairing x x
    exact ge_of_tendsto (pairing_limit x x) (Eventually.of_forall fun i => real_inner_self_nonneg)
  add_left x y z := by
    apply limit_eq
    simp only [add_val,inner_add_left]
    exact (pairing_limit x z).add (pairing_limit y z)
  smul_left x y r := by
    change pairing (r • x) y = r * pairing x y
    apply limit_eq
    simp only [smul_val,real_inner_smul_left]
    exact (pairing_limit x y).const_mul r

end Seq
end Subthree.Ultra
