module

public import ANNS.ChapterIII.DoubleSections

/-! # ANNS III.2.35. Explicit action of every self-map on the dual numbers -/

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

def slope (f : point ⟶ point) : ℂ := (read (pull f infinitesimal)).snd

theorem slope_scale (a : ℂ) : slope (scale a) = a := by
  rw [slope,scale_eps,map_mul,read_scalar,read_eps]
  change a * 1 + 0 * 0 = a
  simp

theorem square_zero_fst {s : functions} (h : s ^ 2 = 0) : (read s).fst = 0 := by
  have e := congrArg TrivSqZeroExt.fst ((map_pow read s 2).symm.trans
    ((congrArg read h).trans (map_zero _)))
  rw [pow_two] at e
  exact eq_zero_of_pow_eq_zero (n := 2) ((pow_two _).trans e)

theorem pull_eps (f : point ⟶ point) : pull f infinitesimal =
    point.scalar (slope f) * infinitesimal := by
  have h : pull f infinitesimal ^ 2 = 0 := by
    rw [← map_pow,infinitesimal_square,map_zero]
  have e := affine_read (pull f infinitesimal)
  rw [square_zero_fst h,affine,map_zero,zero_add] at e
  exact e.symm

theorem pull_affine (f : point ⟶ point) (a b : ℂ) :
    pull f (affine a b) = affine a (b * slope f) := by
  have hc (c : ℂ) : pull f (point.scalar c) = point.scalar c := f.property c
  rw [affine,map_add,map_mul,hc,hc,pull_eps,← mul_assoc,← map_mul,affine]

theorem dual_action (f : point ⟶ point) (s : functions) :
    read (pull f s) = ⟨(read s).fst,(read s).snd * slope f⟩ :=
  (congrArg (fun z ↦ read (pull f z)) (affine_read s).symm).trans
    ((congrArg read (pull_affine f _ _)).trans (read_affine _ _))

end DoublePoint

end Atlas

end ANNS.ChapterIII.ComplexGeometry
