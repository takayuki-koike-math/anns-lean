module

public import ANNS.ChapterIII.ExteriorCoordinates
public import ANNS.ChapterIII.HolomorphicNative

/-! # ANNS p.404. The holomorphic exterior power on the given algebraic exterior powers. -/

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

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame

namespace Exterior

open exteriorPower

variable {i j : P.I}

theorem comp {D F G : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G] (f : D →ₗ[ℂ] F) (g : F →ₗ[ℂ] G) (v : ⋀[ℂ]^k D) :
    exteriorPower.map k g (exteriorPower.map k f v) =
      exteriorPower.map k (g.comp f) v := by
  rw [exteriorPower.map_comp,LinearMap.comp_apply]

theorem change (hi : x ∈ P.U i) (hj : x ∈ P.U j) (v : ⋀[ℂ]^k (H r)) :
    exteriorPower.map k (P.read j x) (exteriorPower.map k (P.write i x) v) =
      exteriorPower.map k (P.changeL i j x).toLinearMap v := by
  rw [comp]
  congr 2
  exact LinearMap.ext fun w ↦ (P.changeL_apply hi hj w).symm

def coordinates (k : ℕ) : Coordinates A (fun x ↦ ↥(⋀[ℂ]^k (V x))) (r.choose k) where
  I := P.I
  U := P.U
  cover := P.cover
  read i x := (pack r k).toLinearMap.comp (exteriorPower.map k (P.read i x))
  write i x := (exteriorPower.map k (P.write i x)).comp (pack r k).symm.toLinearMap
  left i x h v := by
    have he : (P.write i x).comp (P.read i x) = LinearMap.id := LinearMap.ext (P.write_read h)
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      comp,he,exteriorPower.map_id,LinearMap.id_apply]
  right i x h v := by
    have he : (P.read i x).comp (P.write i x) = LinearMap.id := LinearMap.ext (P.read_write h)
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,
      comp,he,exteriorPower.map_id,LinearMap.id_apply,LinearEquiv.apply_symm_apply]
  good i j x hi hj v := by
    apply (change_good (P.changeL_good hi hj) ((pack r k).symm v)).congr
    filter_upwards [(P.U i).isOpen.eventually_mem hi,(P.U j).isOpen.eventually_mem hj] with z a b
    exact congrArg (pack r k) (change P a b ((pack r k).symm v)).symm

abbrev bundle (k : ℕ) : Object A (r.choose k) := (coordinates P k).object

theorem wedge_good {u : ∀ z, Fin k → V z} (h : ∀ j, P.Good (fun z ↦ u z j) x) :
    (bundle P k).data.Good (fun z ↦ ιMulti ℂ k (u z)) x := by
  obtain ⟨i,hi⟩ := P.cover x
  apply ((coordinates P k).good_iff (i := i) hi).mpr
  change A.Good (fun z ↦ pack r k (exteriorPower.map k (P.read i z) (ιMulti ℂ k (u z)))) x
  simp_rw [map_apply_ιMulti]
  exact good_wedge (a := fun z ↦ P.read i z ∘ u z) fun j ↦ (P.good_iff hi).mp (h j)

end Exterior

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
