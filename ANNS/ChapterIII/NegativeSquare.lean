module

public import ANNS.ChapterIII.ConstantSign

/-! # ANNS III.2.25. A two-frame criterion for a holomorphic square of line bundles -/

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

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace HolBundle.Line

open OrderedCech OrderedCech.Comparison GeometricDescent
open ANNS.ChapterII.Ringed.InternalHom (space)
attribute [local instance] OrderedCech.has_ext

variable {A : Atlas X} {ι : Type} {U : ι → Opens X}

variable (L M : Object A 1) {W : Fin 2 → Opens X}

theorem negative_square (r : ChangeIndex L W) (s : ChangeIndex M W) (hw : iSup W = ⊤)
    (he : ∀ x : X, x ∈ W 1 → x ∈ W 0 →
      (L.data.transition (r.index 1) (r.index 0) x).val 0 0 =
      -((M.data.transition (s.index 1) (s.index 0) x).val 0 0)^2) :
    bundleClass L = bundleClass M + bundleClass M := by
  apply (cechIso A).injective
  rw [map_add,pulled_cech L r hw,pulled_cech M s hw,← map_add]
  apply congrArg
  apply square_equiv A W
  intro x
  rw [pulled_value,pulled_value]
  exact he x (x.property 0) (x.property 1)

theorem square_pic (e : bundleClass L = bundleClass M + bundleClass M) :
    cl L = cl M + cl M :=
  (congrArg (picardIso A) e).trans (map_add (picardIso A) (bundleClass M) (bundleClass M))

end HolBundle.Line

end ANNS.ChapterIII.ComplexGeometry
