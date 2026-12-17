module

public import ANNS.ChapterIII.LineBundleOperations
public import ANNS.ChapterIII.BundleActualAtlas

/-! # ANNS p.406. The group of holomorphic line bundles and the cocycle of an actual frame. -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

open RankDescent ANNS.ChapterII.Ringed.Descent.Frame
open ANNS.ChapterII.Ringed.InternalHom (space)

namespace Line

open Descent OrderedCech.Comparison

variable (L M : Object A 1)

/-- On isomorphism classes, the group law is characterized by tensor product. -/
instance (A : Atlas X) : AddCommGroup (BundleClasses A 1) := (picard A).addCommGroup

def picardIso (A : Atlas X) : BundleClasses A 1 ≃+ Pic (space A.functions) :=
  { picard A with
    map_add' := by
      intro x y
      change picard A ((picard A).symm (picard A x + picard A y)) = _
      exact (picard A).apply_symm_apply _ }

def cechIso (A : Atlas X) : BundleClasses A 1 ≃+ Global (units (space A.functions)) 1 :=
  (picardIso A).trans (remark_3_104 (space A.functions))

theorem bundle_tensor : bundleClass (tensor L M) = bundleClass L + bundleClass M := by
  apply (picardIso A).injective
  rw [map_add]
  exact tensor_class L M

theorem bundle_dual : bundleClass (dual L) = -bundleClass L := by
  apply (picardIso A).injective
  rw [map_neg]
  exact dual_class L

theorem bundle_zpower (k : ℤ) : bundleClass (zpower L k) = k • bundleClass L := by
  apply (picardIso A).injective
  rw [map_zsmul]
  exact zpower_class L k

theorem bundle_zero (A : Atlas X) : bundleClass (trivial A) = 0 := by
  apply (picardIso A).injective
  rw [map_zero]
  exact zero A

theorem cech_transition (i j : L.data.I) {U : Opens X}
    (h : U ≤ L.data.U i) (k : U ≤ L.data.U j) (y : U) :
    atPoint A.functions y (L.data.frames.line.atlas.g i j h k) =
      (L.data.transition i j y.val).val 0 0 := by
  rw [cech_coordinate]
  exact congrArg (fun g : ComplexGL 1 ↦ g.val 0 0)
    (evaluate_g L.data.frames.transition i j h k y)

end Line

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
