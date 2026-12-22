module

public import ANNS.ChapterIII.CompactUniversalCover

/-! # ANNS III.2.177. A finite fundamental group forces the sphere -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.NonnegativeCohomology
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : ComplexGeometry.Atlas X} (b : A.Pure 1)

attribute [local instance] carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X]
open Cartier Cartier.Twist Principal KodairaEmbedding
variable (L : HolBundle.Object A 1)

open DeRham ANNS.AlgebraicTopology
open scoped ContinuousMap

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [ConnectedSpace X] in
theorem finite_character (x : X) [Finite (Pi1 X x)]
    (f : Pi1 X x →* Multiplicative ℂ) (a : Pi1 X x) : f a = 1 := by
  obtain ⟨n,hn,e⟩ := (isOfFinOrder_of_finite a).exists_pow_eq_one
  apply IsOfFinOrder.eq_one'
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← map_pow,e,map_one]⟩

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [ConnectedSpace X] in
theorem betti_one_finite [PathConnectedSpace X] (x : X) [Finite (Pi1 X x)] :
    singularBetti X 1 = 0 := by
  let _ : Subsingleton (SingularCohomology X ℂ 1) :=
    ⟨fun u v => (loopCharacters x).injective (MonoidHom.ext fun a =>
      (finite_character x _ a).trans (finite_character x _ a).symm)⟩
  exact Module.finrank_zero_of_subsingleton

include b in
omit [SecondCountableTopology X] in
theorem genus_zero_of_finite (x : X) [Finite (Pi1 X x)] : genus A = 0 := by
  let _ := A.locally_path_connected
  let _ : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let g := Tangent.Hermitian.choose b
  have he : singularBetti X 1 = 2 * genus A := b_one g g.kahler_curve
  rw [betti_one_finite x] at he
  omega

include b in
theorem finite_pi1_iff (x : X) : Finite (Pi1 X x) ↔ genus A = 0 := by
  refine ⟨fun _ => genus_zero_of_finite b x,fun e => ?_⟩
  let _ := (genus_zero_iff_simply_connected b).mp e
  infer_instance

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex
