module

public import ANNS.ChapterIII.PointDilation

/-! # ANNS III.2.35. Global sections of the double point and their unique affine representatives -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace DoublePoint

variable {D E : Opens ℂ}

open Oka TrivSqZeroExt
open scoped DualNumber

open LocalCoordinates

abbrev functions := Sections point.space ⊤

def read : functions →+* DualNumber ℂ :=
  double.toRingHom.comp (globalGerm point (origin 1))

theorem read_inj : Function.Injective read := by
  intro s t h
  apply TopCat.Presheaf.section_ext point.space.sheaf ⊤
  intro x _
  rw [unique 1 x]
  exact double.injective h

theorem read_eps : read infinitesimal = ε := infinitesimal_germ

theorem read_scalar (c : ℂ) : read (point.scalar c) = ⟨c,0⟩ := by
  refine Eq.trans ?_ ((double_apply _).trans (taylor_const c))
  exact congrArg double ((power 1).germRestrict_apply (origin 1) trivial (line.object.scalar c)).symm

def affine (a b : ℂ) : functions := point.scalar a + point.scalar b * infinitesimal

theorem read_affine (a b : ℂ) : read (affine a b) = ⟨a,b⟩ := by
  rw [affine,map_add,map_mul,read_eps,read_scalar,read_scalar]
  apply TrivSqZeroExt.ext
  · change a + b * 0 = a
    simp
  · change 0 + (b * 1 + 0 * 0) = b
    simp

def globalIso : functions ≃+* DualNumber ℂ :=
  RingEquiv.ofBijective read ⟨read_inj,fun ⟨a,b⟩ ↦ ⟨affine a b,read_affine a b⟩⟩

theorem affine_read (s : functions) : affine (read s).fst (read s).snd = s :=
  read_inj (read_affine _ _)

end DoublePoint

end Atlas

end ANNS.ChapterIII.ComplexGeometry
