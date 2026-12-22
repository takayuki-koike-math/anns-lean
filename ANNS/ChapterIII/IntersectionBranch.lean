module

public import ANNS.ChapterIII.IntersectionPicard
public import ANNS.ChapterIII.IntersectionSource
public import ANNS.ChapterIII.PicardIntegerInvariant

/-! # ANNS III.2.142. The integer summand in (199) as a homomorphism on Picard groups -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

/-- A compact Riemann surface mapping into the ambient analytic space. -/
structure Branch (R : LocRingSpC) where
  Y : TopCat.{0}
  hausdorff : T2Space Y
  compact : CompactSpace Y
  countable : SecondCountableTopology Y
  connected : ConnectedSpace Y
  atlas : ComplexGeometry.Atlas Y
  pure : atlas.Pure 1
  map : atlas.object ⟶ R

attribute [instance] Branch.hausdorff Branch.compact Branch.countable Branch.connected
namespace Branch
variable (B : Branch R)

def fromSource (s : Source R Z) (h : IsComplexSpace R) (ha : AnalyticSubset R Z)
    (hi : Components.Irreducible R Z) (hc : IsCompact Z)
    (hp : ∀ z,Dimension.localDim (subspace R Z) z = 1) : Branch R where
  Y := s.domain.space.toTopCat
  hausdorff := s.smooth.hausdorff
  compact := compact_up s ha hc
  countable := s.smooth.countable
  connected := connected_up s h ha hi
  atlas := s.smooth.chart.atlas
  pure := s.pure (p:=1) hp
  map := s.smooth.chart.identification.hom ≫ s.arrow

def toFun (y : B.Y) : R.space := B.map.val.base y

theorem continuous : Continuous B.toFun := B.map.val.base.hom.continuous

def degree : Picard.Classes R →+ ℤ :=
  (algebraicDegree B.pure).comp (restrictLine B.map)

theorem degree_eq (L : Picard.Classes R) :
    B.degree L = algebraicDegree B.pure (restrictLine B.map L) := rfl

theorem degree_topological (h : IsComplexSpace R) {L M : Picard.Classes R}
    (he : Picard.forget h L = Picard.forget h M) : B.degree L = B.degree M :=
  topological_invariant h B.degree he

theorem degree_c1 (h : IsComplexSpace R) {L M : Picard.Classes R}
    (he : Picard.c1 h L = Picard.c1 h M) : B.degree L = B.degree M :=
  B.degree_topological h ((Picard.c1_eq_iff h L M).mp he)

def post (f : R ⟶ T) : Branch T := { B with map := B.map ≫ f }

theorem projection_formula (f : R ⟶ T) (L : Picard.Classes T) :
    (B.post f).degree L = B.degree (restrictLine f L) :=
  congrArg (algebraicDegree B.pure) (restrict_comp B.map f L)

end Branch

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection