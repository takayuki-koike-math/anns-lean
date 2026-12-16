module

public import ANNS.ChapterII.GeometricDescentContinuousDual
public import ANNS.ChapterI.ComplexRealBundle

/-! # ANNS II.3.103. Smooth Hom transitions with no choice of norms on the individual fibers. -/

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

open scoped Bundle
open FiberBundle
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, Module ℂ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V]
variable [FiniteDimensional ℂ F]
variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)]

namespace Smooth
open Bundle.Pretrivialization

theorem complex_change (e e' : Trivialization F (π F V))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] :
    ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,F →L[ℂ] F) ∞
      (fun x ↦ (e.coordChangeL ℂ e' x).toContinuousLinearMap) (e.baseSet ∩ e'.baseSet) := by
  apply ANNS.ComplexBundle.contMDiffOn_complexLinearMap 𝓘(ℝ,H)
  apply (contMDiffOn_coordChangeL (IB := 𝓘(ℝ,H)) (n := ∞) e e').congr
  intro x hx
  apply ContinuousLinearMap.ext
  intro v
  exact (e.coordChangeL_apply (R := ℂ) e' hx v).trans
    (e.coordChangeL_apply (R := ℝ) e' hx v).symm

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, Module ℂ (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℂ G W] [FiniteDimensional ℂ G]
variable [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [∀ x, Module ℝ (W x)] [VectorBundle ℝ G W]
    [ContMDiffVectorBundle ∞ G W 𝓘(ℝ,H)]

theorem hom_change (e e' : Trivialization F (π F V)) (f f' : Trivialization G (π G W))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    [MemTrivializationAtlas f] [MemTrivializationAtlas f'] :
    ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,(F →L[ℂ] G) →L[ℝ] (F →L[ℂ] G)) ∞
      (fun x ↦ (continuousLinearMapCoordChange (RingHom.id ℂ) e e' f f' x).restrictScalars ℝ)
      (e.baseSet ∩ f.baseSet ∩ (e'.baseSet ∩ f'.baseSet)) := by
  let pre : (F →L[ℂ] F) →L[ℝ] ((F →L[ℂ] G) →L[ℝ] (F →L[ℂ] G)) :=
    ((ContinuousLinearMap.compL ℂ F F G).flip).bilinearRestrictScalars ℝ
  let post : (G →L[ℂ] G) →L[ℝ] ((F →L[ℂ] G) →L[ℝ] (F →L[ℂ] G)) :=
    (ContinuousLinearMap.compL ℂ F G G).bilinearRestrictScalars ℝ
  intro x hx
  have ha := (complex_change (H := H) e' e x ⟨hx.2.1,hx.1.1⟩).mono
    (show e.baseSet ∩ f.baseSet ∩ (e'.baseSet ∩ f'.baseSet) ⊆ e'.baseSet ∩ e.baseSet from
      fun _ hy ↦ ⟨hy.2.1,hy.1.1⟩)
  have hb := (complex_change (H := H) f f' x ⟨hx.1.2,hx.2.2⟩).mono
    (show e.baseSet ∩ f.baseSet ∩ (e'.baseSet ∩ f'.baseSet) ⊆ f.baseSet ∩ f'.baseSet from
      fun _ hy ↦ ⟨hy.1.2,hy.2.2⟩)
  exact (post.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hb).clm_comp
    (pre.contMDiff.contMDiffAt.comp_contMDiffWithinAt x ha)

end Smooth

end ANNS.ChapterII.Ringed.GeometricDescent
