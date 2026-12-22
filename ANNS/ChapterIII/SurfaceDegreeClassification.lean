module

public import ANNS.ChapterIII.SurfaceDegreeFlat
public import ANNS.ChapterIII.CurvePicardGenus
public import ANNS.ChapterIII.SerreMetricExistence

/-! # ANNS III.2.141. Classification of the fibres of the degree homomorphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open HolBundle.Presentation.Dolbeault
open Picard.Torus (complexOnO realOnO towerOnO)
attribute [local instance] complexOnO realOnO towerOnO
variable {X : Type} [TopologicalSpace X] [T2Space X] {A : Atlas X}

open ANNS.SimplicialStars ANNS.ChapterIII.SurfaceDegree
open ANNS.AlgebraicTopology (SingularCohomology)
variable {ι : Type} (T : Triangulation X ι) [LinearOrder T.Vertex]
    (o : Orientation T.openStar)
attribute [local instance] Triangulation.finite_vertices

open scoped ContinuousMap
open ANNS.AlgebraicTopology
variable [CompactSpace X] [SecondCountableTopology X]
    (b : A.Pure 1) (h : IsComplexSpace A.object)

include b in
theorem flat_iff_degree (L : HolBundle.Object A 1) :
    Potentials.FlatLines.HasFlatStructure L ↔ degree T o h (Line.cl L) = 0 :=
  flat_iff T o h L (Tangent.Hermitian.choose b)

include b in
theorem zero_degree_unitary (K : Classes A.object) (hK : degree T o h K = 0) :
    ∃! z,Potentials.FlatLines.sheafI A.object z = K :=
  Torus.unitary_class (Tangent.Hermitian.choose b) (Fundamental.Metric.kahler_curve _)
    h K ((degree_zero T o h K).mp hK)

variable [PathConnectedSpace X] {m : ℕ} (e : X ≃ₕ Cell.Surface.Model m)

include b e in
theorem injective_iff : Injective (degree T o h) ↔ m = 0 := by
  let g := Tangent.Hermitian.choose b
  constructor
  · intro hi
    by_contra hm
    obtain ⟨z,hz,_⟩ := two_torsion g h e (Nat.pos_of_ne_zero hm)
    apply hz
    apply Subtype.ext
    exact hi (((degree_zero T o h z.val).mpr z.property).trans (map_zero _).symm)
  · intro hm
    let _ := Torus.finite_O g
    have hv : Subsingleton (Hs (O A.object) 1) :=
      Module.finrank_zero_iff.mp ((Torus.complex_dimension (b:=b)).trans
        ((DeRham.example_2_127 g e).2.1.trans hm))
    exact (sheafDegree T o).injective.comp (c1_injective_of_vanishing h hv)

include b e in
theorem bijective_iff : Bijective (degree T o h) ↔ m = 0 :=
  ⟨fun a => (injective_iff T o b h e).mp a.1,
    fun a => ⟨(injective_iff T o b h e).mpr a,proposition_2_141 T o h b⟩⟩

include b e in
theorem distinct (hm : 0 < m) (d : ℤ) :
    ∃ K M : Classes A.object, degree T o h K = d ∧ degree T o h M = d ∧
      K ≠ M ∧ Picard.forget h K = Picard.forget h M := by
  obtain ⟨K,hK⟩ := proposition_2_141 T o h b d
  obtain ⟨z,hz,_⟩ := two_torsion (Tangent.Hermitian.choose b) h e hm
  have he : degree T o h (K + z.val) = d := by
    rw [map_add,(degree_zero T o h z.val).mpr z.property,add_zero,hK]
  exact ⟨K,K + z.val,hK,he,fun hk => hz (Subtype.ext
    (add_left_cancel (hk.symm.trans (add_zero K).symm))),
    (topological_iff T o h _ _).mp (hK.trans he.symm)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve