module

public import ANNS.ChapterIII.RungePoleLocus
public import ANNS.ChapterIII.DivisorConnected
public import ANNS.ChapterIII.DivisorLocalTest

/-! # ANNS III.2.179. The direct limit is exactly the meromorphic functions with the prescribed poles -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.CurveRunge


open ComplexGeometry ComplexTangent TopologicalSpace Atlas
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart Y}
    {U : Opens X} {K : Set X} {f : X → ℂ} {ε : ℝ}

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry Cartier Cartier.Twist LocalEquation Fractions
variable {R : LocRingSpC} {J D : Cartier.Divisor R} {W : Opens R.space}

open KodairaEmbedding Ohsawa DivisorMetric
open QuotientCoherence (germAt)
open scoped nonZeroDivisors
variable (P : Cartier.Divisor A.object) (hP : Effective P)

open CurveIndex
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext CurveIndex.carrierCompact

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1) {D : Weil.Divisor A.object} (hD : Weil.Effective D)
local notation "Ω" => outside A D

local notation "J₀" => ofWeil A.manifold D

def PolesIn (h : IsComplexManifold R) (s : M R ⊤) (K : Set R.space) : Prop :=
  s = 0 ∨ ∃ f : (M R ⊤)ˣ,f.val = s ∧ negativeSet (toWeil h (principal R ⊤ f)) ⊆ K

include b in
omit [ConnectedSpace X] in
theorem unit_range (f : (M A.object ⊤)ˣ) :
    f.val ∈ range (meromorphic (effectiveCartier hD)) ↔
      negativeSet (toWeil A.manifold (principal A.object ⊤ f)) ⊆ Weil.support D := by
  rw [meromorphic_range,negative_subset A.manifold (A.pure_iff.mpr b),← bounded_multiple _ D hD]
  apply exists_congr
  intro i
  rw [Twist.product_iff,effective_compare A.manifold,toWeil_mul,power_weil,toWeil_ofWeil]

include b in
theorem poles_iff (s : M A.object ⊤) :
    s ∈ range (meromorphic (effectiveCartier hD)) ↔
      PolesIn A.manifold s (Weil.support D) := by
  have : PreconnectedSpace (⊤ : Opens A.object.space) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_univ (α:=X))
  constructor
  · intro hs
    rcases zero_or_unit A.manifold s with h0|hu
    · exact Or.inl h0
    exact Or.inr ⟨hu.unit,rfl,(unit_range b hD hu.unit).mp hs⟩
  rintro (rfl|⟨f,rfl,hf⟩)
  · exact ⟨0,map_zero _⟩
  exact (unit_range b hD f).mpr hf

end ANNS.ChapterIII.CurveRunge
