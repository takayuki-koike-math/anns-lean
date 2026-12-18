module

public import ANNS.ChapterIII.DivisorIdealMembership

/-! # ANNS III.2.65. Natural identification of the ideal sheaf with the inverse twist -/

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

namespace Twist

variable {D E : Divisor R} {f g : (M R U)ˣ} {s t : M R U}

def mapIdeal (hD : Effective D) (U : Opens R.space) :
    (ideal hD).onOpen U →ₗ[Sections R.space U] O D⁻¹ U where
  toFun a := ⟨incl R U a.val,(in_ideal hD a.val).mpr a.property⟩
  map_add' a b := Subtype.ext (map_add (incl R U) a.val b.val)
  map_smul' a b := Subtype.ext (map_mul (incl R U) a b.val)

def idealCoord (hD : Effective D) (U : Opens R.space) :
    (ideal hD).onOpen U ≃ₗ[Sections R.space U] O D⁻¹ U :=
  LinearEquiv.ofBijective (mapIdeal hD U) (by
    refine ⟨fun _ _ e ↦ Subtype.ext (incl_injective R U (congrArg Subtype.val e)),?_⟩
    intro s
    obtain ⟨a,ha,he⟩ := (negative_iff hD s.val).mp s.property
    exact ⟨⟨a,ha⟩,Subtype.ext he⟩)

def idealIso (hD : Effective D) : (ideal hD).asModule ≅ sheaf D⁻¹ := by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U ↦ (idealCoord hD U.unop).toModuleIso) ?_)
  intro U V i
  ext s
  exact Subtype.ext (incl_cut i.unop.le s.val).symm


end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
