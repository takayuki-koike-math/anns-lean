module

public import ANNS.ChapterIII.TautologicalIncidence

/-! # ANNS III.2.15. Proper surjective blow-down and the exceptional fiber. -/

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

open ANNS.Projective Atlas ProjectiveAtlas HolBundle Bundle
open scoped LinearAlgebra.Projectivization Bundle

namespace Tautological

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {p : ℙ ℂ E}

variable (b : E ≃L[ℂ] H (n+1))

theorem proper : IsProperMap (beta b) := by
  let := b.symm.toLinearEquiv.finiteDimensional
  exact isProperMap_snd_of_compactSpace.comp
    ((incidence_closed E).isProperMap_subtypeVal.comp (incidenceHomeo b).isProperMap)

def zeroSection (p : ℙ ℂ E) : Total b := insert b p 0 p.submodule.zero_mem

theorem section_hol : (atlas b).Regular (structureAtlas b) (zeroSection b) :=
  fun _ ↦ (regular_iff b).mpr ⟨identity (atlas b) _,good_const 0⟩

theorem fiber_zero : beta b ⁻¹' {0} = Set.range (zeroSection b) := by
  ext z
  exact ⟨fun h ↦ ⟨line b z,ext b rfl (Eq.symm h)⟩,by rintro ⟨p,rfl⟩; exact rfl⟩

def exceptional : (ℙ ℂ E) ≃ₜ ↥(beta b ⁻¹' ({0} : Set E)) where
  toFun p := ⟨zeroSection b p,rfl⟩
  invFun z := line b z.val
  left_inv _ := rfl
  right_inv z := Subtype.ext (ext b rfl (Eq.symm z.property))
  continuous_toFun := (section_hol b).continuous.subtype_mk _
  continuous_invFun := (projection b).continuous.comp continuous_subtypeVal

def lift (v : E) (hv : v ≠ 0) : Total b :=
  insert b (Projectivization.mk ℂ v hv) v (mem_line v hv)

theorem beta_lift (v : E) (hv : v ≠ 0) : beta b (lift b v hv) = v := rfl

theorem lift_beta (z : Total b) (hz : beta b z ≠ 0) :
    lift b (beta b z) hz = z := ext b (line_eq hz (incident b z)) rfl

theorem surjective : Function.Surjective (beta b) := by
  intro v
  by_cases hv : v = 0
  · exact ⟨zeroSection b (point (frame b 0) 0),hv.symm⟩
  exact ⟨lift b v hv,rfl⟩

theorem injective_off : Set.InjOn (beta b) (beta b ⁻¹' ({0} : Set E)ᶜ) := by
  intro u hu v hv he
  refine ext b ?_ he
  have t := line_eq (show beta b u ≠ 0 from hu) (incident b u)
  have k : beta b u ∈ (line b v).submodule := he.symm ▸ incident b v
  exact t.symm.trans (line_eq hu k)

end Tautological

end ANNS.ChapterIII.ComplexGeometry
