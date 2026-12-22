module

public import ANNS.ChapterIII.SerreBilinear
public import ANNS.ChapterIII.DolbeaultCohomology

/-! # ANNS III.2.121. The integration pairing annihilates boundaries in either variable -/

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
variable (h : P.Metric)
variable [CompactSpace X]
open Dolbeault ANNS.NonnegativeCohomology

theorem exact_right (w : cycles (Q.dbar ⊤ k) l) (v : P.Form ⊤ p q) :
    B.integrate g w.val (P.dbar ⊤ p q v) = 0 := by
  have he := B.stokes g w.val v
  rw [show Q.dbar ⊤ k l w.val = 0 from w.property,B.zero_left,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (by norm_num))

theorem exact_left (w : Q.Form ⊤ k l) (v : cycles (P.dbar ⊤ p) q) :
    B.integrate g (Q.dbar ⊤ k l w) v.val = 0 := by
  have he := B.stokes g w v.val
  rwa [show P.dbar ⊤ p q v.val = 0 from v.property,B.zero_right,mul_zero,add_zero] at he

def cyclic (p q k l : ℕ) :
    cycles (P.dbar ⊤ p) q →ₗ[ℂ] Module.Dual ℂ (cycles (Q.dbar ⊤ k) l) :=
  ((((B.bilinear g p q k l).comp (cycles (P.dbar ⊤ p) q).subtype).flip).comp
    (cycles (Q.dbar ⊤ k) l).subtype).flip

theorem vanish_right (p q k l : ℕ) :
    boundaries (P.dbar ⊤ p) (fun _ w ↦ P.dbar_square w) q ≤ (B.cyclic g p q k l).ker := by
  cases q with
  | zero => exact bot_le
  | succ q =>
    rintro _ ⟨v,rfl⟩
    exact LinearMap.ext fun w ↦ B.exact_right g w v

theorem vanish_left (p q k l : ℕ) :
    boundaries (Q.dbar ⊤ k) (fun _ w ↦ Q.dbar_square w) l ≤
      (B.cyclic g p q k l).flip.ker := by
  cases l with
  | zero => exact bot_le
  | succ l =>
    rintro _ ⟨w,rfl⟩
    exact LinearMap.ext fun v ↦ B.exact_left g w v

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
