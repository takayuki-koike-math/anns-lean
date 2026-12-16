import ANNS.ChapterII.GeometricDescentGlobalOperators

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open Ringed Ringed.Modules Ringed.BundleSections Ringed.GeometricDescent
open Bundle
open scoped Manifold ContDiff
variable {S : TopCat.{0}} {U : Opens S}
open scoped Bundle
open FiberBundle
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, Module ℂ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V]
variable [FiniteDimensional ℂ F]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, Module ℂ (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℂ G W] [FiniteDimensional ℂ G]
variable [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]

-- Both isomorphisms are between actual sheaves of modules.
example : (continuousSections (F →L[ℂ] ℂ) (DualFiber V)).sheaf ≅
    InternalHom.dual (continuousSections F V).sheaf :=
  GeometricDescent.Continuous.dualIso F V

example :
    (GeometricDescent.Continuous.homSections F V G W).sheaf ≅
      InternalHom.homSheaf (continuousSections F V).sheaf (continuousSections G W).sheaf :=
  GeometricDescent.Continuous.homIso F V G W

-- No constant-rank condition on the morphism.
example (u : (continuousSections F V).sheaf ⟶ (continuousSections G W).sheaf)
    (x : S) (φ : DualFiber W x) :
    (continuousHomEquiv ((GeometricDescent.Continuous.paired F V).transpose
      (GeometricDescent.Continuous.paired G W) u)).val x φ =
        φ.comp ((continuousHomEquiv u).val x) :=
  GeometricDescent.Continuous.transpose_fiber u x φ

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)]
variable [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [∀ x, Module ℝ (W x)] [VectorBundle ℝ G W]
    [ContMDiffVectorBundle ∞ G W 𝓘(ℝ,H)]
variable [∀ x, ContinuousSMul ℝ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]

example : (Smooth.dualSections F V H).sheaf ≅ InternalHom.dual (smoothSections F V H).sheaf :=
  Smooth.dualIso F V H

-- Even on a proper open set, the morphisms are precisely sections of the Hom bundle.
example :
    ((smoothSections F V H).sheaf.over U ⟶ (smoothSections G W H).sheaf.over U) ≃
      Descent.Frame.sec (Smooth.homSections F V G W H).sheaf U :=
  (Smooth.operatorFamily F V G W H).overEquiv U

-- A pure tensor in the sheafified tensor product acts by w ⊗ φ ↦ (v ↦ φ(v) w).
example (w : Descent.Frame.sec (smoothSections G W H).sheaf U)
    (φ : Descent.Frame.sec (Smooth.dualSections F V H).sheaf U) (x : U) (v : V x.val) :
    (Smooth.homSections F V G W H).ev ((Smooth.tensorIso F V G W H).hom.val.app
      (Opposite.op U) (RankDescent.pureTensor w φ)) x v =
      (Smooth.dualSections F V H).ev φ x v • (smoothSections G W H).ev w x :=
  Smooth.tensorIso_apply F V G W H w φ x v
