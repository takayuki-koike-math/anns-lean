module

public import ANNS.ChapterIII.SerreWedgeDifferential

/-! # ANNS III.2.121. Integration against the dual bundle, including the noncompact Stokes identity -/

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

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
variable (w : Q.Form ⊤ k l) (v : P.Form ⊤ p q)

def integrate : ℂ := Hodge.integral g (B.wedge w v)

theorem integrate_flip :
    B.flip.integrate g v w = (-1:ℂ)^((k+l)*(p+q)) * B.integrate g w v := by
  unfold integrate Hodge.integral
  simp_rw [fun y ↦ B.density_flip g w v y trivial,integral_const_mul]

variable [T2Space X]

theorem integrate_dbar (hk : IsCompact K)
    (hs : Supported (Q.asMixed ⊤ k l w) K ∨ Supported (P.asMixed ⊤ p q v) K) :
    B.integrate g (Q.dbar ⊤ k l w) v +
      (-1:ℂ)^(k+l) * B.integrate g w (P.dbar ⊤ p q v) = 0 := by
  have h := stokes_part g .anti _ (B.carried w v hs) hk
  have hw := B.carried (Q.dbar ⊤ k l w) v (hs.imp (fun t ↦ t.anti hk.isClosed) id)
  have hv := B.carried w (P.dbar ⊤ p q v) (hs.imp id (fun t ↦ t.anti hk.isClosed))
  unfold Hodge.integral at h
  simp_rw [fun y ↦ B.density_dbar g w v y trivial] at h
  rw [integral_add (Carried.integrable g hw hk)
    ((Carried.integrable g hv hk).const_mul _),integral_const_mul] at h
  exact h

theorem stokes [CompactSpace X] :
    B.integrate g (Q.dbar ⊤ k l w) v +
      (-1:ℂ)^(k+l) * B.integrate g w (P.dbar ⊤ p q v) = 0 :=
  B.integrate_dbar g w v isCompact_univ (.inl fun _ _ he ↦ (he trivial).elim)

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
