module

public import ANNS.ChapterIII.SerreSupports
public import ANNS.ChapterIII.SerreOnClasses
public import ANNS.ChapterIII.DolbeaultDiscard

/-! # ANNS III.2.132. Integration on ordinary and supported Dolbeault classes -/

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

def cyclic_c (p q k l : ℕ) :
    cycles (P.dbar ⊤ p) q →ₗ[ℂ] Module.Dual ℂ (cycles (dc Q b k) l) :=
  ((((B.bilinear_c g p q k l).comp (cycles (P.dbar ⊤ p) q).subtype).flip).comp
    (cycles (dc Q b k) l).subtype).flip

theorem supports_vanish_right (p q k l : ℕ) :
    boundaries (P.dbar ⊤ p) (fun _ w ↦ P.dbar_square w) q ≤ (B.cyclic_c g p q k l).ker := by
  cases q with
  | zero => exact bot_le
  | succ q =>
    rintro _ ⟨v,rfl⟩
    exact LinearMap.ext fun w ↦ B.supports_exact_right g w v

theorem supports_vanish_left (p q k l : ℕ) :
    boundaries (dc Q b k) (dc_square Q b k) l ≤
      (B.cyclic_c g p q k l).flip.ker := by
  cases l with
  | zero => exact bot_le
  | succ l =>
    rintro _ ⟨w,rfl⟩
    exact LinearMap.ext fun v ↦ B.supports_exact_left g w v

def pairingSupport (p q k l : ℕ) : Dol P p q →ₗ[ℂ] Module.Dual ℂ (Dolc Q b k l) :=
  (B.cyclic_c g p q k l).liftQ₂ _ _ (B.supports_vanish_right g p q k l)
    (B.supports_vanish_left g p q k l)

theorem pairingSupport_class (v : cycles (P.dbar ⊤ p) q) (w : cycles (dc Q b k) l) :
    B.pairingSupport g p q k l (classOf (P.dbar ⊤ p) (fun _ u ↦ P.dbar_square u) q v)
      (classOf (dc Q b k) (dc_square Q b k) l w) =
    B.integrate g w.val.val v.val := rfl

theorem pairingSupport_discard [CompactSpace X] (v : Dol P p q) (w : Dolc Q b k l) :
    B.pairingSupport g p q k l v w = B.pairingDol g p q k l v (discard Q b k l w) := by
  obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rfl

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
