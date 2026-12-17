module

public import ANNS.ChapterIII.TautologicalFiber
public import ANNS.ChapterIII.BundleActualAtlas

/-! # ANNS III.2.14. The tautological line bundle with every nonzero homogeneous pivot. -/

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

def read (e : Frame E n) (p : ℙ ℂ E) : Fiber p →ₗ[ℂ] H 1 :=
  LinearMap.pi fun _ ↦ (lead e).toLinearMap.comp p.submodule.subtype

def write (e : Frame E n) (p : ℙ ℂ E) : H 1 →ₗ[ℂ] Fiber p :=
  (LinearMap.proj (0 : Fin 1)).smulRight (generator e p)

theorem read_apply (e : Frame E n) (v : Fiber p) (i : Fin 1) :
    read e p v i = lead e v.val := rfl

theorem write_apply (e : Frame E n) (v : H 1) :
    write e p v = v 0 • generator e p := rfl

def window (e : Frame E n) : Opens (ℙ ℂ E) :=
  ⟨chartDomain (lead e),isOpen_chartDomain _⟩

variable (b : E ≃L[ℂ] H (n+1))

def coordinates : Coordinates (atlas b) (Fiber (E := E)) 1 where
  I := Frame E n
  U := window
  cover p := by
    obtain ⟨i,hi⟩ := ProjectiveAtlas.cover b p
    exact ⟨frame b i,hi⟩
  read := read
  write := write
  left e _ h v := expand e h v
  right e p h w := by
    funext j
    change lead e (w 0 • normalized (lead e) p) = w j
    rw [map_smul,normalized_coordinate _ _ h,smul_eq_mul,mul_one,Subsingleton.elim j 0]
  good e d _ he _ w := by
    apply good_pi.mpr
    intro i
    exact ((good_const (w 0)).smul (good_normalized b e he)).postcomp
      ((lead d).analyticAt _)

/-- The fiber over ℓ is the submodule ℓ itself. -/
abbrev bundle : Object (atlas b) 1 := (coordinates b).object

theorem example_2_14_tautological [FiniteDimensional ℂ E] :
    IsComplexManifold (bundle b).data.total.object ∧ Modules.Rank (bundle b).sheaf 1 := by
  let := ProjectiveAtlas.countable (E := E)
  exact ⟨(bundle b).manifold,(bundle b).rank⟩

def minusOne := (bundle b).sheaf

end Tautological

end ANNS.ChapterIII.ComplexGeometry
