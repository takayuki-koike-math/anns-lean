module

public import ANNS.ChapterII.BundleSheafQuotient

/-! # ANNS II.3.108. Identify all sheaf morphisms with continuous and smooth bundle morphisms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.BundleSections

open Bundle Filter Topology
open scoped Manifold ContDiff
open Descent.Frame
variable {S : TopCat.{0}} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, Module ℂ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, Module ℂ (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℂ G W]

open Splitting
variable [FiniteDimensional ℂ F]

def continuousHomEquiv :
    ((continuousSections F V).sheaf ⟶ (continuousSections G W).sheaf) ≃
      {q : ∀ x, V x →L[ℂ] W x // Continuous (bundleMap F G q)} :=
  (continuous_framed (F := F) (V := V)).homEquiv _ |>.trans
    { toFun b := ⟨onFibers F G b.val,b.property.continuous⟩
      invFun q := ⟨fun x ↦ (q.val x).toLinearMap,compatible_continuous q.property⟩
      left_inv _ := by rfl
      right_inv _ := by apply Subtype.ext; funext x; ext v; rfl }

theorem continuousHomEquiv_apply {U : Opens S}
    (a : (continuousSections F V).sheaf ⟶ (continuousSections G W).sheaf)
    (s : sec (continuousSections F V).sheaf U) (x : U) :
    (continuousSections G W).ev (a.val.app (op U) s) x =
      (continuousHomEquiv a).val x.val ((continuousSections F V).ev s x) :=
  (continuous_framed (F := F) (V := V)).family_apply a s x

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [∀ x, Module ℝ (V x)]
    [VectorBundle ℝ F V]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [∀ x, Module ℝ (W x)]
    [VectorBundle ℝ G W]

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)]

def smoothHomEquiv :
    ((smoothSections F V H).sheaf ⟶ (smoothSections G W H).sheaf) ≃
      {q : ∀ x, V x →L[ℂ] W x //
        ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,F)) (𝓘(ℝ,H).prod 𝓘(ℝ,G)) ∞ (bundleMap F G q)} :=
  (smooth_framed (F := F) (V := V) (H := H)).homEquiv _ |>.trans
    { toFun b := ⟨onFibers F G b.val,b.property.smooth⟩
      invFun q := ⟨fun x ↦ (q.val x).toLinearMap,compatible_smooth q.property⟩
      left_inv _ := by rfl
      right_inv _ := by apply Subtype.ext; funext x; ext v; rfl }

theorem smoothHomEquiv_apply {U : Opens S}
    (a : (smoothSections F V H).sheaf ⟶ (smoothSections G W H).sheaf)
    (s : sec (smoothSections F V H).sheaf U) (x : U) :
    (smoothSections G W H).ev (a.val.app (op U) s) x =
      (smoothHomEquiv a).val x.val ((smoothSections F V H).ev s x) :=
  (smooth_framed (F := F) (V := V) (H := H)).family_apply a s x

end ANNS.ChapterII.Ringed.BundleSections
