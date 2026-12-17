module

public import ANNS.ChapterIII.CoordinateBundle
public import ANNS.ChapterIII.RestrictedMap

/-! # ANNS pp.404,409. Reindex finite coordinates without changing fibers. -/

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

namespace Coordinates

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    (c : Coordinates A V r) (h : r = s)

def indexEquiv : H r ≃ₗ[ℂ] H s := by
  subst s
  exact LinearEquiv.refl ℂ _

def reindex : Coordinates A V s where
  I := c.I
  U := c.U
  cover := c.cover
  read i x := (indexEquiv h).toLinearMap.comp (c.read i x)
  write i x := (c.write i x).comp (indexEquiv h).symm.toLinearMap
  left i x hx w := by
    subst s
    exact c.left i x hx w
  right i x hx w := by
    subst s
    exact c.right i x hx w
  good i j x hi hj v := by
    subst s
    exact c.good i j x hi hj v

theorem reindex_good {u : ∀ x, V x} :
    (c.reindex h).object.data.Good u x ↔ c.object.data.Good u x := by
  subst s
  obtain ⟨i,hi⟩ := c.cover x
  exact ((c.reindex rfl).good_iff (i := i) hi).trans (c.good_iff (i := i) hi).symm

def reindexIso : (c.reindex h).object.data.Iso c.object.data := by
  subst s
  refine ⟨fun _ ↦ LinearEquiv.refl _ _,?_⟩
  apply ((c.reindex rfl).object.data.map_iff _).mpr
  apply BundleSections.compatible_of_good
  intro f x hf
  exact (c.reindex_good rfl (u := f)).mp hf

end Coordinates

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
