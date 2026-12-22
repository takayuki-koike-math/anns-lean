module

public import ANNS.ChapterIII.SerreSheafDuality
public import ANNS.ChapterIII.FlatLineCriterionSections
public import ANNS.ChapterIII.UnitaryLineClasses
public import ANNS.ChapterIII.CanonicalSheaf
public import ANNS.ChapterIII.ReductionRegularSet

/-! # ANNS III.2 (241). Compare the Serre partner with the Picard inverse and compute its dimension. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Elliptic

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open Filter ComplexTangent HolBundle Serre
open ANNS.NonnegativeCohomology
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} (b : B.Pure 1)
variable {M : Serre.Coefficients B} (d : Modules.Invertible M)

def CanonicalZero : Prop := HolBundle.Line.cl (Tangent.canonical b) = 0

theorem canonicalRank : Modules.Invertible (Tangent.omega b 1) :=
  RankDescent.rank_of_iso (Tangent.canonicalIso b).symm (Tangent.canonical b).rank

include d

theorem twistRank : Modules.Invertible (Serre.twist b M) :=
  Framing.invertible_tensor (canonicalRank b) (RankDescent.dual_rank d)

theorem twistClass (k : CanonicalZero b) :
    lineClass (Serre.twist b M) (twistRank b d) = -lineClass M d := by
  have a : lineClass (Tangent.omega b 1) (canonicalRank b) = 0 :=
    ((class_eq_iff _ (Tangent.canonical b).rank).mpr ⟨(Tangent.canonicalIso b).symm⟩).trans k
  exact (Framing.remark_3_104_tensor (canonicalRank b) (RankDescent.dual_rank d)).trans
    (by rw [a,zero_add,RankDescent.dual_class])

theorem twistFlat (k : CanonicalZero b) (j : SpaceBundle.Flat.definition_2_123 B.object M 1) :
    SpaceBundle.Flat.definition_2_123 B.object (Serre.twist b M) 1 := by
  obtain ⟨z,hz⟩ := (sheaf_image_iff d).mpr j
  refine (sheaf_image_iff (R := B.object) (twistRank b d)).mp ⟨-z,?_⟩
  rw [map_neg,hz,twistClass b d k]

variable [T2Space X] [CompactSpace X] [SecondCountableTopology X]

omit d in
theorem dualDimension (j : SpaceBundle.Flat.definition_2_123 B.object M 1) :
    Module.Finite ℂ (Serre.Group B M 1) ∧
    Module.finrank ℂ (Serre.Group B M 1) =
      Module.finrank ℂ (Serre.Group B (Serre.twist b M) 0) := by
  obtain ⟨_,E,⟨e⟩,_⟩ := (HolBundle.Presentation.flat_bundle_iff (A := B)).mp j
  obtain ⟨f,g⟩ := Serre.finite_pair b e 1 0
  let u := (Serre.induced e (Tangent.Hermitian.choose b) (q := 1) (l := 0) rfl).toLinearEquiv
  let v : StrongDual ℂ (Serre.Group B (Serre.twist b M) 0) ≃ₗ[ℂ]
      (Serre.Group B (Serre.twist b M) 0 →ₗ[ℂ] ℂ) :=
    LinearMap.toContinuousLinearMap.symm
  exact ⟨f,(u.trans v).finrank_eq.trans (by
    rw [Module.finrank_linearMap,Module.finrank_self,mul_one])⟩

variable [ConnectedSpace X]

theorem dimension (k : CanonicalZero b) (j : SpaceBundle.Flat.definition_2_123 B.object M 1) :
    Module.Finite ℂ (Serre.Group B M 1) ∧
    (Module.finrank ℂ (Serre.Group B M 1) = 0 ∨ Module.finrank ℂ (Serre.Group B M 1) = 1) ∧
    (Module.finrank ℂ (Serre.Group B M 1) = 1 ↔ lineClass M d = 0) := by
  let : CompactSpace B.object.space := inferInstanceAs (CompactSpace X)
  let : ConnectedSpace B.object.space := inferInstanceAs (ConnectedSpace X)
  obtain ⟨f,g⟩ := dualDimension b j
  obtain ⟨_,h,h'⟩ := FlatLine.via_class (example_2_31_i B.manifold)
    (Components.manifold_reduced B.manifold) (twistRank b d) (twistFlat b d k j)
  rw [twistClass b d k,neg_eq_zero] at h'
  rw [g]
  exact ⟨f,h,h'⟩

theorem vanishing (k : CanonicalZero b) (j : SpaceBundle.Flat.definition_2_123 B.object M 1)
    (e : lineClass M d ≠ 0) : Subsingleton (Serre.Group B M 1) := by
  obtain ⟨f,h,h'⟩ := dimension b d k j
  rcases subsingleton_or_nontrivial (Serre.Group B M 1) with h₁|h₁
  · exact h₁
  have hp := (Module.finrank_pos_iff (R := ℂ)).mpr h₁
  exact False.elim (e (h'.mp (h.resolve_left (ne_of_gt hp))))

abbrev scalar (B : ComplexGeometry.Atlas X) : Serre.Coefficients B :=
  SheafOfModules.unit (Modules.ring B.object.space.toRingedSpace)

omit d in
theorem scalarDimension (k : CanonicalZero b) :
    Module.Finite ℂ (Serre.Group B (scalar B) 1) ∧
    Module.finrank ℂ (Serre.Group B (scalar B) 1) = 1 := by
  have v : Modules.Invertible (scalar B) := unit_invertible _
  have e : lineClass (scalar B) v = 0 := unit_class _
  have j : SpaceBundle.Flat.definition_2_123 B.object (scalar B) 1 :=
    (sheaf_image_iff (R := B.object) v).mp ⟨0,(map_zero _).trans e.symm⟩
  have h := dimension b v k j
  exact ⟨h.1,h.2.2.mpr e⟩

end ANNS.ChapterIII.FiberExpansion.Elliptic

