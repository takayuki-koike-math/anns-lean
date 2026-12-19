module

public import ANNS.ChapterIII.SerreBetaIntegral

/-! # ANNS III.2.121. Separation of compactly supported forms by integration in both variables -/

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
include h in
theorem separate_right (hp : k = n-p) (hq : l = n-q) (v : P.Form ⊤ p q)
    (hv : Compact (P.asMixed ⊤ p q v))
    (he : ∀ w : Q.Form ⊤ k l, B.integrate g w v = 0) : v = 0 := by
  subst k l
  by_contra hne
  exact B.positive_test g h v hv hne (he _)

theorem separate_left (h' : Q.Metric) (hk : p = n-k) (hl : q = n-l) (w : Q.Form ⊤ k l)
    (hw : Compact (Q.asMixed ⊤ k l w))
    (he : ∀ v : P.Form ⊤ p q, B.integrate g w v = 0) : w = 0 := by
  apply B.flip.separate_right g h' hk hl w hw
  intro v
  rw [B.integrate_flip,he,mul_zero]

theorem separate [CompactSpace X] (hk : p+k = n) (hl : q+l = n) (w : Q.Form ⊤ k l)
    (he : ∀ v : P.Form ⊤ p q, B.integrate g w v = 0) : w = 0 :=
  B.separate_left g Q.metric_exists.some (by omega : p = n-k) (by omega : q = n-l) w
    ⟨_,isCompact_univ,fun _ _ e ↦ (e trivial).elim⟩ he

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
