module

public import ANNS.ChapterI.NativeCechDifferential
public import ANNS.ChapterI.NativeCechRows
public import ANNS.ChapterI.NativeOpenFlatComplex
public import ANNS.ChapterI.FirstQuadrantTranspose

/-! # I.8.54: the native flat-bundle Cech-de Rham total complex

The signed operators are actual restrictions and the connection constructed
from the flat cocycle. Their squares, anticommutation, and positive row
exactness are proved on a general manifold, with arbitrary open covers.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeCechFlat
open BundleConnection.Primal NativeCechForms

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {κ : Type*} (U : κ → Opens M)

theorem differential_square (p q : ℕ) (a : Cochain A U p q) :
    differential A (c.nativePrimalConnection hc A) U (p+1) q
      (differential A (c.nativePrimalConnection hc A) U p q a)=0 := by
  funext t
  exact NativeOpenFlat.d_square c hc A (intersection U t) p (a t)

def signedDiagram : FirstQuadrant.Diagram (fun p q ↦ Cochain A U q p) where
  horizontal p q := coboundary A U q p
  vertical p q := (-1 : ℂ)^p • differential A (c.nativePrimalConnection hc A) U q p
  horizontal_square p q x := LinearMap.congr_fun (coboundary_square A U q p) x
  vertical_square p q x := by
    change (-1 : ℂ)^p • differential A (c.nativePrimalConnection hc A) U (q+1) p
      ((-1 : ℂ)^p • differential A (c.nativePrimalConnection hc A) U q p x)=0
    rw [map_smul,differential_square,smul_zero,smul_zero]
  anticommute p q x := by
    change coboundary A U (q+1) p
      ((-1 : ℂ)^p • differential A (c.nativePrimalConnection hc A) U q p x)+
        (-1 : ℂ)^(p+1) • differential A (c.nativePrimalConnection hc A) U q (p+1)
          (coboundary A U q p x)=0
    rw [map_smul,differential_coboundary,pow_succ,mul_neg_one,
      ← add_smul,add_neg_cancel,zero_smul]

variable [T2Space M] [SigmaCompactSpace M]

theorem signedDiagram_rows : (signedDiagram c hc A U).transpose.ColumnsExact := by
  intro p q x hx
  exact (show x ∈ (coboundary A U p q).range from (row_exact A U p q).symm ▸ hx)

end ANNS.NativeCechFlat
