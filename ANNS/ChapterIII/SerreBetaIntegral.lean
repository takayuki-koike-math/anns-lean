module

public import ANNS.ChapterIII.SerreBetaNormalization
public import ANNS.ChapterIII.SerreBilinear
public import ANNS.ChapterIII.SmoothL2Definite
public import ANNS.ChapterIII.SmoothMetricExists

/-! # ANNS III.2.121. Equality of the integration pairing and the smooth L² pairing -/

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

variable (h : P.Metric) (u v : P.Form ⊤ p q)

theorem value_beta (x : X) :
    Hodge.value g (B.wedge (B.beta g h ⊤ p q u) v) x =
      Hodge.point g h (P.asMixed ⊤ p q v) (P.asMixed ⊤ p q u) x := by
  obtain ⟨a,hx⟩ := Hodge.inside P (U := ⊤) (show x ∈ (⊤ : Opens X) from trivial)
  rw [Hodge.point,Hodge.value_eq g _ a hx,Hodge.value_eq g _ a hx,
    localDensity,localDensity,B.beta_normalization g h u v a ⟨_,a.val.to_domain hx⟩]

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

theorem integrate_beta :
    B.integrate g (B.beta g h ⊤ p q u) v =
      l2 g h (P.asMixed ⊤ p q v) (P.asMixed ⊤ p q u) :=
  integral_congr_ae (ae_of_all _ (B.value_beta g h u v))

theorem positive_test [T2Space X] (hu : Compact (P.asMixed ⊤ p q u)) (he : u ≠ 0) :
    B.integrate g (B.beta g h ⊤ p q u) u ≠ 0 := by
  rw [B.integrate_beta]
  intro hz
  exact he (P.asMixed_injective ⊤ p q ((l2_definite g h hu hz).trans (map_zero _).symm))

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
