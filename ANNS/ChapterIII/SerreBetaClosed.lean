module

public import ANNS.ChapterIII.SerreTestSeparation
public import ANNS.ChapterIII.CompactDolbeaultHodge

/-! # ANNS III.2.121. Closedness of the dual test form for a harmonic representative -/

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

theorem harmonic_test (u : harmonic g h p (q+1)) (v : P.Form ⊤ p q) :
    B.integrate g (B.beta g h ⊤ p (q+1) u.val) (P.dbar ⊤ p q v) = 0 := by
  rw [B.integrate_beta,l2_symm,
    (orthogonal_split g h p (q+1)).2.2.1 u.val u.property (P.dbar ⊤ p q v) ⟨v,rfl⟩,map_zero]

theorem beta_closed (hp : p ≤ n) (hq : q ≤ n) (u : harmonic g h p q) :
    Q.dbar ⊤ (n-p) (n-q) (B.beta g h ⊤ p q u.val) = 0 := by
  cases q with
  | zero =>
    apply Q.asMixed_injective ⊤ (n-p) (n-0+1)
    rw [map_zero]
    exact degree_vanish b (B.beta g h ⊤ p 0 u.val |> Q.dbar ⊤ (n-p) (n-0)).property.2
      (.inr (by omega))
  | succ q =>
    apply B.separate g (p := p) (q := q) (by omega) (by omega)
    intro v
    have e := B.stokes g (B.beta g h ⊤ p (q+1) u.val) v
    rwa [B.harmonic_test g h u v,mul_zero,add_zero] at e

theorem harmonic_positive (u : harmonic g h p q) (hu : u ≠ 0) :
    B.integrate g (B.beta g h ⊤ p q u.val) u.val ≠ 0 :=
  B.positive_test g h _ ⟨_,isCompact_univ,fun _ _ e ↦ (e trivial).elim⟩
    (fun e ↦ hu (Subtype.ext e))

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
