module

public import ANNS.ChapterIII.SerreSignedComparison
public import ANNS.ChapterIII.SerreCanonicalMaps

/-! # ANNS III.2.132. Smooth forms as continuous currents on both test complexes -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)]
variable {P} {Q : Presentation A W r}
open scoped ComplexConjugate ComplexOrder Matrix
set_option maxRecDepth 6000
set_option maxHeartbeats 1850000
set_option backward.defeqAttrib.useBackward true

namespace Partners
variable (B : Partners P Q)

open Hodge Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open MeasureTheory HodgeVolume
variable {b : A.Pure n} (g : Fundamental.Metric b)
variable {k l : ℕ} {K : Set X}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open Dolbeault ANNS.NonnegativeCohomology

open FormTopology DolbeaultQuotient
variable (C : Cover P) (D : Cover Q) (L : CompactExhaustion X)

def asSupported (p k q l : ℕ) : compactA Q b k l →ₗ[ℂ] StrongDual ℂ (C.Global p q) :=
  curryCL (((B.bilinear_c g p q k l).comp (C.readForm p q).toLinearMap).flip)
    (fun w ↦ B.integral_continuous g C p q w)

def asOrdinary (p k l q : ℕ) : P.Form ⊤ p q →ₗ[ℂ] StrongDual ℂ (D.LF k l L) :=
  curryCL (((B.bilinear_c g p q k l).flip.comp (D.compactForm k l L b).toLinearMap).flip)
    (fun v ↦ B.integralLF_continuous g D L k l v)

theorem asSupported_signed (p k : ℕ) :
    Signed (C.differential p) (dc Q b k) (B.asSupported g C p k) := by
  intro q l
  refine ⟨-((-1:ℂ)^(k+l)),neg_ne_zero.mpr (pow_ne_zero _ (by norm_num)),fun w v ↦ ?_⟩
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left (B.supports_dbar g w (C.readForm p q v))

theorem asOrdinary_signed (p k : ℕ) :
    Signed (D.dCompact k L) (P.dbar ⊤ p) (B.asOrdinary g D L p k) := by
  intro l q
  refine ⟨-((-1:ℂ)^(k+l))⁻¹,neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (by norm_num))),
    fun v w ↦ ?_⟩
  rw [neg_mul,← mul_neg]
  have hc : (-1:ℂ)^(k+l) ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hc
  rw [mul_inv_cancel_left₀ hc]
  exact eq_neg_of_add_eq_zero_right (B.supports_dbar g (D.compactForm k l L b w) v)

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
