module

public import ANNS.ChapterII.FlatSequenceRows
public import ANNS.ChapterII.FlatSequenceTransfer

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Coordinates for the two short exact sequences. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open FunctionRegularity SheafModules BundleConnection.Primal OrderedCech
open Filter Topology
open scoped ContDiff Manifold

variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] {c : CousinData.Cocycle J M B} (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
attribute [local instance] OrderedCech.Comparison.enough ANNS.ChapterII.sections_additive lemma_3_69
set_option maxRecDepth 4096


open Realized HomologicalComplex

def asGlobal (q : ℕ) : BundleConnection.Primal.Forms A q ≃+
    (allSections M).obj ((forms c hc A).abComplex.X q) :=
  (Open.globalEquiv A q).symm.toAddEquiv

def asFamily (Φ : Supports M) (q : ℕ) : (forms c hc A).Term Φ q ≃+
    (AbelianSupports.Γ Φ).obj ((forms c hc A).abComplex.X q) :=
  let e := (eval AddCommGrpCat.{0} (ComplexShape.up ℕ) q).mapIso (supportedModel (forms c hc A) Φ)
  AddEquiv.ofBijective e.hom.hom ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance)

def asSupported (q : ℕ) : Forms.compact A q ≃+
    (AbelianSupports.Γ (Supports.compact M)).obj ((forms c hc A).abComplex.X q) :=
  (Forms.compactEquiv A q).symm.toAddEquiv.trans (asFamily hc A (Supports.compact M) q)

end ANNS.ChapterII.LocalDeRham.LinearPull
