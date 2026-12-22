module

public import ANNS.ChapterIII.ContractionReduction
public import ANNS.ChapterIII.ContractionOpen

/-! # ANNS III.2.183–184. Morphisms and isomorphisms over the given open subspaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open SteinFactorization
variable {S W : LocRingSpC} 
open Oka.Grauert.AnalyticSpace
variable (h : IsComplexSpace R) (k : IsComplexSpace T) (f : R ⟶ T)
variable (V : Opens R.space) (U : Opens T.space)
variable (e : ∀ x, x ∈ V ↔ f.val.base x ∈ U)

def restrictTo (e : ∀ x, x ∈ V ↔ f.val.base x ∈ U) : R.restrict V ⟶ T.restrict U :=
  OkaSpace.map (onOpens (OkaSpace.holomorphic h k f) V U e)

theorem restrictTo_comp :
    restrictTo h k f V U e ≫ LocRingSpC.inclusion T U =
      LocRingSpC.inclusion R V ≫ f :=
  congrArg OkaSpace.map (onOpens_comp (OkaSpace.holomorphic h k f) V U e)

theorem restrictTo_apply (x : V) :
    ((restrictTo h k f V U e).val.base x).val = f.val.base x.val :=
  onOpens_apply (OkaSpace.holomorphic h k f) V U e x

theorem restricted (p : IsReduction f) :
    IsProperMap (restrictTo h k f V U e).val.base ∧
      IsIso (structureMap (restrictTo h k f V U e)) := by
  have a := onOpens_projection (OkaSpace.holomorphic h k f) V U e (p.projection h)
  exact ⟨a.proper,(iso_iff_bijective _).mpr a.sections⟩

theorem restricted_finite {y : U} (w : (f.val.base ⁻¹' {y.val}).Finite) :
    ((restrictTo h k f V U e).val.base ⁻¹' {y}).Finite :=
  onOpens_finite (OkaSpace.holomorphic h k f) V U e (y := y) w

include h k e in
theorem isomorphism (p : IsReduction f)
    (w : ∀ y ∈ U, (f.val.base ⁻¹' {y}).Finite) :
    ∃ b : R.restrict V ≅ T.restrict U,
      b.hom ≫ LocRingSpC.inclusion T U = LocRingSpC.inclusion R V ≫ f := by
  have := onOpens_iso (OkaSpace.holomorphic h k f) V U e (p.projection h) w
  exact ⟨OkaSpace.functor.mapIso (asIso (onOpens (OkaSpace.holomorphic h k f) V U e)),
    restrictTo_comp h k f V U e⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

