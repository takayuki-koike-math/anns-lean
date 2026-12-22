import ANNS.ChapterIII.CurvePrincipalization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback LocalEquation Fractions
open scoped nonZeroDivisors

variable {I : DefiningIdeal R}


set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open Dimension
open scoped ENat
open Reduction Normalization

variable (h : IsComplexManifold R) (b : PureDim R 1)

open Crossings
attribute [local instance] OpenLift.incl_open

include h b in
example (hi : I.IsCoherent) (hn : NonzeroOnComponents I) :
    LogResolution I (𝟙 R) :=
  Curve.resolve h b hi hn

include h b in
example (hi : I.IsCoherent) (hn : NonzeroOnComponents I) :
    ∃! D : Cartier.Divisor R, DefinesIdeal I D ∧ Crossings.HasSNC (toWeil h D) :=
  Curve.formula h b hi hn

include h b in
example (hi : I.IsCoherent) (hn : NonzeroOnComponents I) (hx : x ∈ I.support) :
    Monomial I x :=
  Curve.monomial h b hi hn hx

variable (r : IsComplexSpace R) (hr : ComplexGeometry.Reduced R)
  (hd : ∀ z,localDim R z = 1)

include hd in
example (hi : I.IsCoherent) (hc : Dense I.supportᶜ) :
    Principalized I (ν r hr) :=
  Curve.pull r hr hd hi hc

include hd in
example : Crossings.Simple (space r hr) ((ν r hr).val.base ⁻¹' singular R) :=
  (Curve.remark_2_72 r hr hd).2.2.2

include r hr hd in
example {K : Set R.space} (hc : IsCompact K) : (K ∩ singular R).Finite :=
  Curve.finite_centers r hr (fun z => (hd z).le) hc

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
