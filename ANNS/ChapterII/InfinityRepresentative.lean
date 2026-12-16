module

public import ANNS.ChapterII.InfinityBoundary
public import ANNS.ChapterII.LocalDRSupport

/-! # ANNS II.3.72–73. Existence of global representatives near infinity. Choice independence. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Diagram

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

open OpenDerived (evaluate intrinsic asComplex localModel wholeModel Computes resMap)
open CompactMV.Intrinsic.Elements (classOf)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
variable (D : Diagram E X) {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)


open CompactSequence (outside reverse)
set_option maxRecDepth 4096

/-- A global cochain smooth in the required sense and closed at infinity. -/
structure EndLift (q : ℕ) (y : D.AtInfinity q) where
  C : Compacts X
  s : D.OpenCycles (outside C) q
  b : (D.P q).obj ⊤
  z : D.CompactCycles (q+1)
  represents : D.endLeg C q (D.openClass _ q s) = y
  extendsOn : D.restrictOpen (le_top : outside C ≤ ⊤) q b = s.val
  derivative : z.val.val = D.δ q b

theorem endLift_exists (q : ℕ) (y : D.AtInfinity q) : Nonempty (D.EndLift q y) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨C,c,hc⟩ := D.endLeg_surj q y
  obtain ⟨L,i,b,hb⟩ := Localization.extend_near_infinity (Coeff X)
    (D.w q).soft C c.val
  let s := D.resCycle (reverse i) q c
  have he : D.restrictOpen (le_top : outside L ≤ ⊤) q b = s.val := hb
  have hz : D.δ q b ∈ D.Compact (q+1) := by
    apply ((D.w (q+1)).compact_iff _).mpr
    refine ⟨L,?_⟩
    exact (D.restrict_d (le_top : outside L ≤ ⊤) q b).trans
      ((congrArg (D.dOpen (outside L) q) he).trans s.property)
  let z : D.CompactCycles (q+1) := ⟨⟨D.δ q b,hz⟩,Subtype.ext (D.sq q b)⟩
  refine ⟨⟨L,s,b,z,?_,he,rfl⟩⟩
  exact (congrArg (D.endLeg L q) (D.openRestrict_class (reverse i) q c).symm).trans
    ((D.endLeg_comp i q _).trans hc)

theorem endBoundary_lift (q : ℕ) (y : D.AtInfinity q) (l : D.EndLift q y) :
    D.endBoundary k q y = D.compactClass (q+1) l.z :=
  (congrArg (D.endBoundary k q) l.represents.symm).trans
    (D.endBoundary_class k l.C q l.s l.b l.extendsOn l.z l.derivative)

include k in
theorem endLift_independent (q : ℕ) (y : D.AtInfinity q) (u v : D.EndLift q y) :
    D.compactClass (q+1) u.z = D.compactClass (q+1) v.z :=
  (D.endBoundary_lift k q y u).symm.trans (D.endBoundary_lift k q y v)

theorem endBoundary_unique {G : SheafOfModules.{0} (Coeff X)} {b : G ⟶ D.K.X 0}
    (l : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K b) (q : ℕ) :
    D.endBoundary k q = D.endBoundary l q := by
  ext x
  obtain ⟨u⟩ := D.endLift_exists q x
  exact (D.endBoundary_lift k q x u).trans (D.endBoundary_lift l q x u).symm

end ANNS.ChapterII.LocalDeRham.Diagram
