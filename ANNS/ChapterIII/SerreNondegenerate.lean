module

public import ANNS.ChapterIII.SerreOnClasses
public import ANNS.ChapterIII.SerreBetaClosed

/-! # ANNS III.2.121. Two-sided nondegeneracy from the harmonic representative theorem -/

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

theorem pairingDol_injective (hp : p + k = n) (hq : q + l = n) :
    Injective (B.pairingDol g p q k l) := by
  have ek : k = n-p := by omega
  have el : l = n-q := by omega
  subst k l
  let H := P.metric_exists.some
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨u,rfl⟩ := (harmonicIso g H p q).surjective v
  suffices u = 0 by rw [this,map_zero]
  by_contra e
  apply B.harmonic_positive g H u e
  let z : cycles (Q.dbar ⊤ (n-p)) (n-q) :=
    ⟨B.beta g H ⊤ p q u.val,B.beta_closed g H (by omega) (by omega) u⟩
  exact DFunLike.congr_fun hv (classOf _ (fun _ w ↦ Q.dbar_square w) _ z)

theorem pairingDol_flip_injective (hp : p + k = n) (hq : q + l = n) :
    Injective (B.pairingDol g p q k l).flip := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  apply B.flip.pairingDol_injective g ((Nat.add_comm k p).trans hp) ((Nat.add_comm l q).trans hq)
  rw [map_zero]
  apply LinearMap.ext
  intro v
  rw [B.pairingDol_flip,show B.pairingDol g p q k l v w = 0 from DFunLike.congr_fun hw v,
    mul_zero,LinearMap.zero_apply]

theorem perfect (hp : p + k = n) (hq : q + l = n) :
    (B.pairingDol g p q k l).IsPerfPair := by
  let H := P.metric_exists.some
  have := finite_harmonic g H p q
  have := Module.Finite.equiv (harmonicIso g H p q)
  exact LinearMap.IsPerfPair.of_injective (B.pairingDol_injective g hp hq)
    (B.pairingDol_flip_injective g hp hq)

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
