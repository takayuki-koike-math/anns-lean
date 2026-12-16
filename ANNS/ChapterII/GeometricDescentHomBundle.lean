module

public import ANNS.ChapterII.GeometricDescentHomChange

/-! # ANNS II.3.103. Smoothness of the native complex Hom bundle over a smooth real base. -/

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
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, Module ℂ (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℂ G W] [FiniteDimensional ℂ G]
variable [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [∀ x, Module ℝ (W x)] [VectorBundle ℝ G W]
    [ContMDiffVectorBundle ∞ G W 𝓘(ℝ,H)]
variable [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
variable [∀ x, ContinuousSMul ℝ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]

namespace Smooth

omit [FiniteDimensional ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [FiniteDimensional ℂ G]
    [VectorBundle ℝ G W] in
theorem realHom : VectorBundle ℝ (F →L[ℂ] G) (fun x ↦ V x →L[ℂ] W x) :=
  ANNS.ComplexBundle.realVectorBundle

theorem smoothHom [VectorBundle ℝ (F →L[ℂ] G) (fun x ↦ V x →L[ℂ] W x)] :
    ContMDiffVectorBundle ∞ (F →L[ℂ] G) (fun x ↦ V x →L[ℂ] W x) 𝓘(ℝ,H) := by
  constructor
  rintro _ _ ⟨p,⟨e,f,he,hf,rfl⟩,rfl⟩ ⟨p',⟨e',f',he',hf',rfl⟩,rfl⟩
  let _ : MemTrivializationAtlas e := he
  let _ : MemTrivializationAtlas e' := he'
  let _ : MemTrivializationAtlas f := hf
  let _ : MemTrivializationAtlas f' := hf'
  apply (hom_change (H := H) e e' f f').congr
  intro x hx
  apply ContinuousLinearMap.ext
  intro L
  change (e.continuousLinearMap (RingHom.id ℂ) f).coordChangeL ℝ
      (e'.continuousLinearMap (RingHom.id ℂ) f') x L = _
  rw [Trivialization.coordChangeL_apply _ _ hx]
  exact (Bundle.Pretrivialization.continuousLinearMapCoordChange_apply
    (RingHom.id ℂ) e e' f f' x hx L).symm

end Smooth

end ANNS.ChapterII.Ringed.GeometricDescent
