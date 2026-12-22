module

public import ANNS.ChapterIII.NormalizationSections
public import ANNS.ChapterIII.NormalizationIsomorphism
public import ANNS.ChapterIII.OkaComplexSpace

/-! # ANNS III.2.167. Third coherence and normalization for every reduced complex space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1570000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set Filter
open Coherence
open Oka.Grauert.Normalize
open scoped Topology
variable {R T : LocRingSpC} {x : R.space} {U V : Opens R.space}

open LocRingSpC (inclusion)

variable (h : IsComplexSpace R) (r : Reduced R)

/-- Written using only the ANNS open subspaces and equality in LocRingSpC. -/
def IsomorphismOver (q : T ⟶ R) (D : Opens R.space) : Prop :=
  ∃ e : T.restrict ((Opens.map q.val.base).obj D) ≅ R.restrict D,
    e.hom ≫ inclusion R D = inclusion T ((Opens.map q.val.base).obj D) ≫ q

/-- The canonical morphism from the structure sheaf becomes restriction to
the regular locus under the isomorphism of sheaves of rings. -/
theorem direct_ring_compatible :
    Modules.mapRing (ThickModel.ringed (ν h r)) ≫ (direct_ring h r).hom =
      inclusionMap h r := rfl

theorem source_complex : IsComplexSpace (space h r) := OkaSpace.complex (source h r)

theorem dense_regular : Dense ((ν h r).val.base ⁻¹' Reduction.regular R) := by
  rw [← regular_eq h r]
  exact dense_lifts (modelAtlas h r)

/-- Normality is imposed on the original CommRingCat stalks. Finiteness
uses the same definition as for the other finite holomorphic maps in ANNS. -/
structure IsNormalization (h : IsComplexSpace R) (r : Reduced R) (q : T ⟶ R) : Prop where
  complex : IsComplexSpace T
  normal : NormalSpace T
  finite : ComplexGeometry.Atlas.Ramification.FiniteMap q
  onto : Function.Surjective q.val.base
  dense : Dense (q.val.base ⁻¹' Reduction.regular R)
  overNormal : IsomorphismOver q (normalLocus h r)
  direct : Nonempty ((Modules.direct (ThickModel.ringed q)).obj
      (SheafOfModules.unit (structureSheaf T)) ≅ sheaf h r)
  algebra : ∃ e : (TopCat.Sheaf.pushforward RingCat q.val.base).obj (structureSheaf T) ≅
      rings h r, Modules.mapRing (ThickModel.ringed q) ≫ e.hom = inclusionMap h r

theorem normalization : IsNormalization h r (ν h r) :=
  ⟨source_complex h r,normal_space h r,finite_map h r,surjective h r,dense_regular h r,
    over_normal h r,⟨direct_module h r⟩,direct_ring h r,direct_ring_compatible h r⟩

theorem third_coherence :
    Coherent (sheaf h r) ∧ ∃ (Y : LocRingSpC) (q : Y ⟶ R), IsNormalization h r q :=
  ⟨coherent h r,space h r,ν h r,normalization h r⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization

