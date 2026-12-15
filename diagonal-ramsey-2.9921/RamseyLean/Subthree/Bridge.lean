import Subthree.Listed
import Subthree.Sequence
import Subthree.Comparison

/-! A partial formalization of the proposed sub-three bound.

The three hypotheses at the end of this file are proof obligations.
In particular there is no assertion that the extraction exists.
The counterexample theorem is unconditional. -/
noncomputable section
namespace Subthree
open MeasureTheory Filter Topology Ramsey Compare

variable {s : Setting} {P : Plan s}

/-- Every counterexample to the proposed asymptotic statement would
produce one of the actual table families and a sequence of graph states.
Neither the probabilistic comparison nor its inputs are used here. -/
theorem counterexample (hn : ¬ Conclusion) :
    ∃ (s : Setting) (P : Plan s), Listed P ∧ Nonempty (Run P) := by
  by_contra! h
  apply hn
  apply of_list
  intro s P hp
  by_contra ha
  obtain ⟨r⟩ := of_failure ha
  exact (h s P hp).false r

def J (d t : ℝ) := (d+(1-d)*t)*Real.log (1+t*(1-d)/d) +
  (1-d)*(1-t)*Real.log (1-t)

/-- Candidate limiting data. A further subsequence is allowed, and
regular kernels must be supplied. The two probability vectors, the
row law, the overlaps and the edge colour are fixed by the graph. -/
structure Lift (r : Run P) where
  φ : ℕ → ℕ
  sub : StrictMono φ
  R : ∀ n, Bool → Fin (r.x (φ n)).count → Fin (r.x (φ n)).count → ℝ
  U : Type
  Ω : Type
  M : Type
  [uSpace : MeasurableSpace U]
  [oSpace : MeasurableSpace Ω]
  [mSpace : MeasurableSpace M]
  C : Codes U
  ρ : Measure U
  prob : IsProbabilityMeasure ρ
  law : U → Measure Ω
  Λ : U → Measure M
  sig : ∀ u, SigmaFinite (Λ u)
  a : Model Ω M
  lists : Model.Lists Ω M
  windows : ℕ → Set M
  z : U → ℝ
  gram : ∀ n, Factors ((r.x (φ n)).frame (R n))
  /-- Additional almost-sure structure, for instance the representation
  of the regular variables and of the process of shared marks. -/
  regular : U → Prop
  /-- Identifies the available comparison tests for this data. -/
  tests : U → Budget → Prop

attribute [instance] Lift.uSpace Lift.oSpace Lift.mSpace

namespace Lift
variable {r : Run P} (L : Lift r)

def frames (n : ℕ) := (r.x (L.φ n)).frame (L.R n)

structure Calibrated : Prop where
  red : L.a.D true = Real.exp (-(P.a + Real.log r.d₁)/s.w)
  blue : L.a.D false = Real.exp (-(P.c + s.u*Real.log r.d₂)/s.w)
  first : L.a.μ true = 1/s.w
  second : L.a.μ false = s.u/s.w
  J₁ : L.a.J true = J r.d₁
  J₂ : L.a.J false = J r.d₂

/-- The input still needed from §§4–53. Includes the graph estimates
and the convergence and uncoloured splitting assertions in Inputs.
The regular cost K remains a parameter. -/
structure Extracted : Prop where
  calibration : L.Calibrated
  input : Inputs L.frames L.C L.ρ L.law L.a L.Λ L.lists L.windows
  integrable : Integrable L.z L.ρ
  covariance : Tendsto (fun n => (L.gram n).pair) atTop (𝓝 (∫ u, L.z u ∂L.ρ))
  properties : ∀ᵐ u ∂L.ρ, L.regular u ∧
    (0 ≤ L.z u → Associated ((L.law u).map (pair L.a)))

def OnFibre (u : L.U) : Prop :=
  L.regular u ∧ 0 ≤ L.z u ∧ IsProbabilityMeasure (L.law u) ∧
    Associated ((L.law u).map (pair L.a))

theorem select (E : L.Extracted) :
    ∃ u, L.OnFibre u ∧ L.a.AllPrices (L.law u) (L.Λ u) L.lists := by
  let : IsProbabilityMeasure L.ρ := L.prob
  let : ∀ u, SigmaFinite (L.Λ u) := L.sig
  obtain ⟨u,⟨hr,ha⟩,hz,hp,h⟩ := graph_to_law E.input L.gram E.integrable E.covariance E.properties
  exact ⟨u,⟨hr,hz,hp,ha hz⟩,h⟩

/-- The lower-bound obligation only receives the single-marginal
moment tests, as used for the variance and scale restrictions. -/
def Marginals : Prop :=
  ∀ u, L.OnFibre u → (∀ j (t : Ratio), L.a.Ordinary (L.law u) (.single j t.val)) →
    ∃ B, L.tests u B ∧ B.Pass ∧ B.Lower L.a (L.law u)

/-- The upper-bound obligation receives the two coloured tests on the
same law. It must give the branch estimates before scalar interpolation. -/
def Intensities : Prop :=
  ∀ u, L.OnFibre u → (∀ j (t : Ratio),
      L.a.Ordinary (L.law u) (.mixed j t.val) ∧
      L.a.Ordered (L.law u) (L.Λ u) L.lists j t.val) →
    ∀ B, L.tests u B → B.Tilt L.a (L.law u)

theorem incompatible (E : L.Extracted) (F : L.Marginals) (I : L.Intensities) : False := by
  obtain ⟨u,hu,_,prices⟩ := L.select E
  obtain ⟨B,hB,hc,hl⟩ := F u hu (fun j t => (prices j t).2.1)
  have ht := I u hu (fun j t => ⟨(prices j t).1,(prices j t).2.2⟩) B hB
  let : IsProbabilityMeasure (L.law u) := hu.2.2.1
  exact B.impossible L.a (L.law u) hu.2.2.2 hc ht hl

end Lift

/-- The three open parts must be proved for the *same* extraction. -/
theorem of_estimates
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (extract : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Extracted)
    (marginals : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Marginals)
    (intensities : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Intensities) : Conclusion := by
  by_contra hn
  obtain ⟨s,P,hp,⟨r⟩⟩ := counterexample hn
  exact (build P hp r).incompatible (extract P hp r) (marginals P hp r) (intensities P hp r)

end Subthree
