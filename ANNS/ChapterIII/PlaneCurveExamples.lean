module

public import ANNS.ChapterIII.PlaneCurveFermat
public import ANNS.ChapterIII.PlaneCurveAffine
public import ANNS.ChapterIII.CurveEllipticCover
public import ANNS.ChapterIII.CurveGenusZero

/-! # ANNS Exercise III.3. Conics, cubics and the actual Fermat curve of III.2.53 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

open ANNS.ChapterII.SheafModules OrderedCech OrderedCech.Comparison Descent
open HolBundle.Line
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {A : Atlas X} {ι : Type} {W : ι → Opens X}

open QuotientCoherence (germAt)
open LocalEquation Fractions Principal Along LocRingSpC
attribute [local instance] PlaneCurve.countable PlaneCurve.connects
variable {d : ℕ} {i j : Ind} {x : Plane} {T : Opens Plane}

open Integration CurveIndex Intersection Weil

namespace Equation

theorem conic (f : Equation 2) (hr : Intersection.Reduced f.weil) (hs : f.Nonsingular) :
    Nonempty ((f.riemann hr hs).Biholo (standard 1)) := by
  let _ := isCompact_iff_compactSpace.mp f.compact
  let _ := isConnected_iff_connectedSpace.mp (f.connected (by decide) hs)
  exact projective_line_of_genus_zero (f.dim hr hs) (f.genus_2 hr hs)

theorem cubic (f : Equation 3) (hr : Intersection.Reduced f.weil) (hs : f.Nonsingular) :
    TranslationCurve.IsElliptic (f.riemann hr hs) := by
  let _ := isCompact_iff_compactSpace.mp f.compact
  let _ := isConnected_iff_connectedSpace.mp (f.connected (by decide) hs)
  exact (genus_one_iff_elliptic (f.dim hr hs)).mp (f.genus_3 hr hs)

end Equation

namespace Diagonal
variable (d : ℕ) (hd : 1 ≤ d)

include hd in
theorem nonsingular : (form d).Simple := by
  intro i
  have e : (form d).affinePoly i = chart d := funext (chart_eq d i)
  rw [e]
  exact simple d hd

abbrev surface := (form d).smoothAtlas (nonsingular d hd)

theorem genus_eq : genus (surface d hd) = (d-1)*(d-2)/2 :=
  (form d).genus_simple hd (nonsingular d hd)

include hd in
theorem connected : IsConnected (form d).locus :=
  (form d).connected hd ((form d).simple_smooth (nonsingular d hd))

theorem fermat_connected : IsConnected Fermat.curve := cubic ▸ connected 3 (by decide)

theorem fermat_genus : genus Fermat.submanifold.atlas = 1 := by
  let _ := isCompact_iff_compactSpace.mp Fermat.closed.isCompact
  let _ := isCompact_iff_compactSpace.mp (form 3).compact
  have e : genus (surface 3 (by decide)) = 1 := genus_eq 3 (by decide)
  exact (genus_homeomorph Fermat.dimension ((form 3).dim
    ((form 3).simple_reduced (nonsingular 3 (by decide)))
    ((form 3).simple_smooth (nonsingular 3 (by decide)))) (Homeomorph.setCongr cubic.symm)).trans e

theorem fermat_elliptic : TranslationCurve.IsElliptic Fermat.submanifold.atlas := by
  let _ := isCompact_iff_compactSpace.mp Fermat.closed.isCompact
  let _ := isConnected_iff_connectedSpace.mp fermat_connected
  exact (genus_one_iff_elliptic Fermat.dimension).mp fermat_genus

end Diagonal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
