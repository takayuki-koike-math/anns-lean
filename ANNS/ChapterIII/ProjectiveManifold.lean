module

public import ANNS.ChapterIII.ProjectiveOverlap

/-! # ANNS III.2.3(iii). Complex projective space, arbitrary dimension including zero -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveAtlas

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

variable (b : E ≃L[ℂ] H (n+1))

def frame (j : Fin (n+1)) : Frame E n := b.trans (pivot j)

theorem cover (p : ℙ ℂ E) : ∃ j, p ∈ (affine (frame b j)).e.source := by
  change ∃ j, b p.rep j ≠ 0
  by_contra! hh
  exact p.rep_ne_zero (b.injective ((funext hh).trans (map_zero b).symm))

def chosen (p : ℙ ℂ E) := frame b (cover b p).choose

def atlas : Atlas (ℙ ℂ E) where
  chart p := affine (chosen b p)
  mem p := (cover b p).choose_spec
  transition p q _ hp hq := transition (chosen b p) (chosen b q) hp hq

theorem admissible (e : Frame E m) : (atlas b).Admits (affine e) :=
  fun p hp ↦ ⟨transition _ _ ((atlas b).mem p) hp,transition _ _ hp ((atlas b).mem p)⟩

theorem independent (b' : E ≃L[ℂ] H (m+1)) : (atlas b).Equivalent (atlas b') :=
  ⟨fun p ↦ transition (chosen b p) (chosen b' p) ((atlas b).mem p) ((atlas b').mem p),
    fun p ↦ transition (chosen b' p) (chosen b p) ((atlas b').mem p) ((atlas b).mem p)⟩

theorem pure : (atlas b).Pure n := fun _ ↦ rfl

theorem countable [FiniteDimensional ℂ E] : SecondCountableTopology (ℙ ℂ E) := by
  let := FiniteDimensional.proper ℂ E
  have h : IsOpenQuotientMap (Projectivization.mk' ℂ (V := E)) :=
    ⟨Projectivization.isQuotientMap_mk'.surjective,
     Projectivization.isQuotientMap_mk'.continuous,Projectivization.isOpenMap_mk'⟩
  exact Topology.IsOpenQuotientMap.secondCountableTopology h

theorem example_2_3_projective [FiniteDimensional ℂ E] :
    IsComplexManifold (atlas b).object ∧ PureDim (atlas b).object n ∧ CompactSpace (ℙ ℂ E) := by
  let := countable (E := E)
  exact ⟨(atlas b).manifold,((atlas b).pure_iff).mpr (pure b),inferInstance⟩

abbrev standard (n : ℕ) : Atlas (ℙ ℂ (H (n+1))) :=
  atlas (ContinuousLinearEquiv.refl ℂ _)

theorem standard_chart (j : Fin (n+1)) : (standard n).Admits (affine (pivot j)) :=
  admissible _ _

theorem standard_manifold (n : ℕ) : IsComplexManifold (standard n).object ∧
    PureDim (standard n).object n ∧ CompactSpace (ℙ ℂ (H (n+1))) :=
  example_2_3_projective _

@[instance_reducible] def zero_point : Unique (ℙ ℂ (H 1)) := by
  let e := pivot (0 : Fin (0+1))
  have hs (p : ℙ ℂ (H 1)) : p ∈ chartDomain (lead e) := by
    change p.rep 0 ≠ 0
    intro h
    apply p.rep_ne_zero
    exact funext fun i ↦ (congrArg p.rep (Subsingleton.elim i 0)).trans h
  exact ⟨⟨point e 0⟩,fun p ↦ (point_ratios e (hs p)).symm.trans
    (congrArg (point e) (Subsingleton.elim _ _))⟩

end ProjectiveAtlas

end ANNS.ChapterIII.ComplexGeometry
