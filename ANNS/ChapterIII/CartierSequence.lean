module

public import ANNS.ChapterIII.CartierStalk
public import ANNS.ChapterII.RingedDescent
public import ANNS.ChapterII.TransitionExact

/-! # ANNS III.2.67. The quotient map of sheaves and the inclusion of holomorphic units -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

open OrderedCech OrderedCech.Comparison

def meromorphicUnits (R : LocRingSpC) : AbSheaf R.space.toTopCat := by
  let := CommGrpCat.forget₂CommMonAdj.isRightAdjoint
  exact (sheafCompose _ (forget₂ CommRingCat CommMonCat.{0} ⋙
    CommMonCat.units ⋙ commGroupAddCommGroupEquivalence.functor)).obj (Fractions.sheaf R)

def additive (R : LocRingSpC) : AbSheaf R.space.toTopCat :=
  (sheafCompose _ commGroupAddCommGroupEquivalence.functor).obj (Cartier.sheaf R)

def inclusion (R : LocRingSpC) : Descent.units R.space.toRingedSpace ⟶ meromorphicUnits R where
  hom := {
    app := fun U ↦ AddCommGrpCat.ofHom (holUnits R U.unop).toAdditive
    naturality := by
      intro U V i
      ext x
      exact (restrict_holUnits i.unop.le (Additive.toMul x)).symm }

def project (R : LocRingSpC) : meromorphicUnits R ⟶ additive R where
  hom := {
    app := fun U ↦ AddCommGrpCat.ofHom (principal R U.unop).toAdditive
    naturality := fun _ _ _ ↦ rfl }

theorem project_epi (R : LocRingSpC) : Epi (project R) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi (project R)).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff (project R).hom).mpr
  intro U d x hx
  obtain ⟨V,hv,i,f,hf⟩ := section_equation (Additive.toMul d) hx
  exact ⟨V,i,⟨Additive.ofMul f,hf⟩,hv⟩

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
