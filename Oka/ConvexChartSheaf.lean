module

public import Oka.ConvexLocalChart

/-! The comparison with a local Stein model identifies the function sheaves in both directions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

section
variable [LocallyCompactSpace X] (H : Convex A) [T2Space X] [SecondCountableTopology X] (a : Atlas A)

abbrev functions : Functions (Space A) := (descent H a).model

abbrev projection : Map A (functions H a) (π A) := (descent H a).projection

theorem projection_iso : IsIso (projection H a).ringMap := (descent H a).projection_iso

end

namespace Model
open Stein.Open
variable [LocallyCompactSpace X] (H : Convex A) (M : Model A U)
variable [T2Space X] [SecondCountableTopology X] (a : Atlas A)
include a

theorem chart : Chart (onOpen (functions H a) (inner H U)) M.B (M.comparison H) where
  emb := M.embedding H a
  pull := by
    intro V D i t
    let S := up (inner H U) V
    have h : pre (π A) S ≤ M.back D := by
      intro x hx
      obtain ⟨z,hz,e⟩ := (show point A x ∈ S from hx)
      let y : U := ⟨x,(mem_inner H).mp z.property _ (Eq.symm e)⟩
      apply (M.back_iff y).mpr
      rw [← (M.comp_eq H a z y).mpr e]
      exact i hz
    refine ⟨ρ A.R h (pull M.map.ringMap D t),fun z hz => ?_⟩
    let w : pre (π A) S := (descent H a).repr
      ⟨z.val.val,(up_mem _ z.val).mpr z.property⟩
    exact (A.res h w _).trans (M.map.ev t ⟨atSection H z.val,hz⟩)
  forward := by
    intro V s
    let D : Opens M.Y := ⟨_,(M.embedding H a).isOpenMap _ V.isOpen⟩
    let S := up (inner H U) V
    have h : M.back D ≤ pre (π A) S := by
      rintro _ ⟨x,hx,rfl⟩
      exact (Set.ext_iff.mp (M.image_eq H a V) x).mp hx
    obtain ⟨t,ht⟩ := M.full.lift D (ρ A.R h s)
    refine ⟨D,t,rfl,fun z hz => ?_⟩
    let y := atSection H z.val
    let x : M.back D := ⟨y.val,(M.back_iff y).mpr hz⟩
    exact (A.res h x _).symm.trans (ht ⟨y,hz⟩)

end Model
end Oka.Grauert.Convexity
