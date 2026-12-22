module

public import ANNSUedaBridge.AdicPlaneStalk
public import ANNSUedaBridge.AdicSplitTransfer

/-! # ANNS IV.2.20. Identification of the germ ideal at every point of the analytic center -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace Cylinder.Plane
open FormalPrinciple.Change

open Oka (HolGerm)
variable {U V : Opens E} {p : E}

open Tower

abbrev point (z : ℂ) : E := (z,0)

theorem chart_germ (h : p ∈ U) (s : atlas.Ring U) :
    chart p (germAt R h s) = Oka.germAt (Atlas.extend s) p (regular s h) :=
  at_germ h s

theorem chart_w (z : ℂ) :
    chart (point z) (germAt R (U:=⊤) (x:=point z) trivial globalW) = w ℂ := by
  rw [chart_germ]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro q
  exact (section_value globalW (p:=q+point z) trivial).trans (add_zero q.2)

theorem axis_ideal (z : ℂ) :
    (J.atPoint (point z)).map (chart (point z)).toRingHom = I := by
  rw [J,DefiningIdeal.generated_germs,Set.range_const,Ideal.map_span,Set.image_singleton]
  exact congrArg (fun a => Ideal.span {a}) (chart_w z)

abbrev seriesMap (z : ℂ) := expansion.comp (chart (point z)).toRingHom

theorem comparison (z : ℂ) :
    DenseMap (J.atPoint (point z)) (CommonDomain.transverse 0) (seriesMap z) :=
  (splitAxis ℂ).dense.comp (DenseMap.of_equiv _ (axis_ideal z))

attribute [local instance] CommonDomain.transverse_complete

def expand (z : ℂ) :
    Limit (J.atPoint (point z)) ≃+* PowerSeries (ANNS.HolomorphicGerm.O 0) :=
  (comparison z).completion

theorem expand_of (z : ℂ) (a : LocalRing R (point z)) :
    expand z (of (J.atPoint (point z)) a) = expansion (chart (point z) a) :=
  (comparison z).completion_of a

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
