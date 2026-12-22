module

public import ANNS.ChapterIII.RungeLimitRestriction
public import ANNS.ChapterIII.RungeLevelPoles

/-! # ANNS III.2.179. The restriction map of III.2.179 and its precise image -/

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

variable [T2Space X] [SecondCountableTopology X]
    {D : Weil.Divisor A.object} (hD : Weil.Effective D)
local notation "Ω" => outside A D
local notation "J₀" => ofWeil A.manifold D

include hD in
theorem outside_one (x : X) (hx : x ∈ Ω) :
    Cartier.value A.object x J₀ = 1 :=
  (off_iff J₀ (effectiveCartier hD) x).mp (divisor_nonzero hD x hx)

abbrev Limit := PoleLimit (effectiveCartier hD)

def restriction : Limit hD →+ A.Ring Ω :=
  restrictLimit J₀ (effectiveCartier hD) (outside_one hD)

theorem restriction_eq (s : Limit hD) :
    incl A.object Ω (restriction hD s) =
      res le_top (meromorphic (effectiveCartier hD) s) :=
  restrict_meromorphic J₀ (effectiveCartier hD) (outside_one hD) s

theorem restriction_range (u : Ω → ℂ) :
    (∃ s,(restriction hD s).val = u) ↔ u ∈ algebra (effectiveCartier hD) Ω :=
  restrict_image J₀ _ (outside_one hD) u

omit [T2Space X] [SecondCountableTopology X] in
def continuousSection (A : Atlas X) (U : Opens X) (s : A.Ring U) : C(U,ℂ) :=
  ⟨s.val,continuous_iff_continuousAt.mpr fun x =>
    ((Atlas.extend_good s x.property).continuousAt.comp
      (continuous_subtypeVal.continuousAt (x:=x))).congr
      (Eventually.of_forall fun y => Atlas.extend_eq s y)⟩

abbrev compactOpenTopology (A : Atlas X) (U : Opens X) : TopologicalSpace (A.Ring U) :=
  TopologicalSpace.induced (continuousSection A U) inferInstance

end ANNS.ChapterIII.CurveRunge
