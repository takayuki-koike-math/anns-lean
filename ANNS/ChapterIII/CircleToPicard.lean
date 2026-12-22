module

public import ANNS.ChapterIII.CircleCoefficients

/-! # ANNS III.2.130. The morphism to the unit sheaf and the additive map into the Picard group -/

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

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

namespace FlatLines
open Plurisubharmonic.Poles
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
open scoped Classical
set_option synthInstance.maxHeartbeats 260000

theorem scalar_res (s : Phase R U) (i : V ≤ U) :
    scalar R ((loc R).obj.map (homOfLE i).op s) =
      R.space.presheaf.map (homOfLE i).op (scalar R s) := by
  apply scalar_ext (scalar_germ _)
  intro x
  rw [germAt_res i x.property]
  exact scalar_germ s ⟨x.val,i x.property⟩

def inclusion (R : LocRingSpC) : loc R ⟶ hol R where
  hom := {
    app := fun U ↦ AddCommGrpCat.ofHom (embed R U.unop)
    naturality := by
      intro U V i
      ext s
      exact Additive.toMul.injective (Units.ext (scalar_res s i.unop.le)) }

def I (R : LocRingSpC) :
    Global (loc R) 1 →+ Descent.Pic R.space.toRingedSpace :=
  (Descent.remark_3_104 R.space.toRingedSpace).symm.toAddMonoidHom.comp
    (globalCoeff (inclusion R) 1).hom

theorem I_cech (z : Global (loc R) 1) :
    Descent.remark_3_104 R.space.toRingedSpace (I R z) = globalCoeff (inclusion R) 1 z :=
  AddEquiv.apply_symm_apply _ _

def valAt (R : LocRingSpC) {U : Opens R.space} (s : UnitSec R U) (x : U) : ℂ :=
  R.value x (toUnit R s).val

theorem valAt_ne (s : UnitSec R U) (p : U) : valAt R s p ≠ 0 :=
  ((toUnit R s).isUnit.map (R.value p)).ne_zero

theorem valAt_add (s t : UnitSec R U) (p : U) :
    valAt R (s+t) p = valAt R s p * valAt R t p :=
  map_mul (R.value p) (toUnit R s).val (toUnit R t).val

theorem valAt_res (s : UnitSec R U) (i : V ≤ U) (p : V) :
    valAt R ((hol R).obj.map (homOfLE i).op s) p =
      valAt R s ⟨p.val,i p.property⟩ :=
  value_res i (toUnit R s).val p

theorem valAt_inclusion (s : Phase R U) (p : U) :
    valAt R ((inclusion R).hom.app (op U) s) p = phase R s p :=
  scalar_value (scalar_germ s) p

end FlatLines

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
