module

public import ANNS.ChapterII.GeometricDescentCharts

/-! # ANNS II.3.103. Continuous and smooth section sheaves have exactly the rank of the model fiber. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, Module ℂ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V]
variable [FiniteDimensional ℂ F]


def sectionsFrames {P : Regular B V}
    (e : ∀ x : S, BasisChart P ⟨(trivializationAt F V x).baseSet,
      (trivializationAt F V x).open_baseSet⟩ (Fin (Module.finrank ℂ F))) :
    Frames P.sheaf (Module.finrank ℂ F) where
  I := S
  U x := ⟨(trivializationAt F V x).baseSet,(trivializationAt F V x).open_baseSet⟩
  cover := top_unique (fun x _ ↦
    Opens.mem_iSup.mpr ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ x⟩)
  e x := Triv.reindex (e x).chart (Equiv.refl _)

def continuousFrames : Frames (continuousSections F V).sheaf (Module.finrank ℂ F) := by
  apply sectionsFrames (F := F)
  intro x
  let e := trivializationAt F V x
  refine ofTrivialization e (coordinates F) ?_ ?_
  · intro f y hy hf i
    exact ((continuous_apply i).comp (coordinates F).continuous).continuousAt.comp
      (continuous_read (e := e) hy hf)
  · exact fun v _ hx ↦ continuous_write (e := e) v hx

theorem continuous_rank : Rank (continuousSections F V).sheaf (Module.finrank ℂ F) :=
  continuousFrames.rank

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [∀ x, Module ℝ (V x)]
    [VectorBundle ℝ F V]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)]

def smoothFrames : Frames (smoothSections F V H).sheaf (Module.finrank ℂ F) := by
  apply sectionsFrames (F := F)
  intro x
  let e := trivializationAt F V x
  refine ofTrivialization e (coordinates F) ?_ ?_
  · intro f y hy hf i
    let l : F →L[ℝ] ℂ := ((ContinuousLinearMap.proj i).comp
      (coordinates F).toContinuousLinearMap).restrictScalars ℝ
    exact l.contMDiff.contMDiffAt.comp y (smooth_read (e := e) hy hf)
  · exact fun v _ hx ↦ smooth_write (e := e) v hx

theorem smooth_rank : Rank (smoothSections F V H).sheaf (Module.finrank ℂ F) :=
  smoothFrames.rank

end ANNS.ChapterII.Ringed.GeometricDescent
