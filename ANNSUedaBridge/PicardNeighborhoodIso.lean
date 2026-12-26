module

public import ANNSUedaBridge.PicardGermCohomology

/-! # ANNS IV.6.9. The two natural identifications in (304) -/

@[expose] public section
noncomputable section
namespace ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open OrderedCech OrderedCech.Comparison
open ANNS.ChapterIV.SteinLimit
open FormalPrinciple.Change
open Function Set
open scoped Classical
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 5300
set_option Elab.async false

open FramePullback

/-- The same neighborhood colimit as in IV.6.4, along the reduced center. -/
abbrev neighborhoodPic (A : ANM) := Germ A.radical.inclusionMap

/-- Cohomology of the germ as the direct limit of the ambient groups on opens. -/
abbrev neighborhoodH (A : ANM) :=
  colimit (Along.system A.support (ambientUnits A.X) 1)

/-- The sheaf of units of the inverse image ring of convergent ambient germs. -/
def germUnits (R : LocRingSpC) (Z : Set R.space) :
    germs R Z ≅ Descent.units (Near.subspace R Z) := by
  let j := Near.inclusion R Z
  have h : ∀ y, IsIso (j.hom.stalkMap y) :=
    fun y => (ConcreteCategory.isIso_iff_bijective _).mpr (Near.tracePoint_bijective R Z y)
  have := unitsIsoOfStalk j h
  exact asIso (unitComparison j)

def germPic (R : LocRingSpC) (Z : Set R.space) :
    Hs (germs R Z) 1 ≃+ Descent.Pic (Near.subspace R Z) :=
  (changeCoefficients (germUnits R Z) 1).trans (derived (Near.subspace R Z)).symm

variable (A : ANM) (k : IsCompact A.support)
theorem center_range : base A.radical.inclusionMap = A.support :=
  A.radical.inclusion_range.trans A.radical_support

/-- Equation (304), first arrow. The coefficients keep ambient germs. -/
def equation_304 (k : IsCompact A.support) :
    neighborhoodPic A ≃+ Hs (germs A.X A.support) 1 :=
  compactTrace A.complex (center_range A) k

/-- Equation (304), second arrow. -/
def equation_304_pic (k : IsCompact A.support) :
    neighborhoodPic A ≃+ Descent.Pic (Near.subspace A.X A.support) :=
  (equation_304 A k).trans (germPic A.X A.support)

/-- The comparison for the direct limit of H¹, from II.3.112. -/
def compareLimit (k : IsCompact A.support) :
    neighborhoodH A ≃+ Hs (germs A.X A.support) 1 := by
  let _ := A.complex.hausdorff
  let c := Along.comparison A.support (ambientUnits A.X) 1
  exact AddEquiv.ofBijective c.hom
    ((ConcreteCategory.isIso_iff_bijective c).mp
      (Along.theorem_3_112 k (ambientUnits A.X) 1))

/-- Picard classes of the germ as classes in the neighborhood cohomology group. -/
def picardToLimit (k : IsCompact A.support) : neighborhoodPic A ≃+ neighborhoodH A :=
  (equation_304 A k).trans (compareLimit A k).symm

/-- A class represented on any open neighborhood maps to its actual colimit leg. -/
theorem picardToLimit_apply (k : IsCompact A.support)
    (V : Opens A.X.space) (h : A.support ⊆ (V : Set A.X.space))
    (x : localH (R := A.X) V) :
    picardToLimit A k (germ ((center_range A).le.trans h) (fromOpenH A.complex V x)) =
      colimit.ι (Along.system A.support (ambientUnits A.X) 1) (op ⟨V,h⟩) x := by
  apply (compareLimit A k).injective
  rw [picardToLimit,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  exact (traceHom_fromOpenH A.complex (center_range A) ((center_range A).le.trans h) x).trans
    (Along.comparison_apply (F := ambientUnits A.X) (n := 1) ⟨V,h⟩ x).symm

end ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter
