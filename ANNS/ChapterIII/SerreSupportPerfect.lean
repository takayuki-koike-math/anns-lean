module

public import ANNS.ChapterIII.DolbeaultCompactForget
public import ANNS.ChapterIII.SerreSupportClasses
public import ANNS.ChapterIII.SerreDolbeaultIso

/-! # ANNS III.2.132. Perfect supported pairing for compact manifolds -/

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

variable [CompactSpace X]
open FormTopology

theorem perfect_support (hp : p+k = n) (hq : q+l = n) :
    (B.pairingSupport g p q k l).IsPerfPair := by
  let H := P.metric_exists.some
  have := finite_harmonic g H p q
  have := Module.Finite.equiv (harmonicIso g H p q)
  apply LinearMap.IsPerfPair.of_injective
  · intro x y hxy
    apply B.pairingDol_injective g hp hq
    apply LinearMap.ext
    intro u
    obtain ⟨w,rfl⟩ := (forgetIso Q b k l).surjective u
    rw [forgetIso_apply,← pairingSupport_discard,← pairingSupport_discard,hxy]
  · intro x y hxy
    apply (forgetIso Q b k l).injective
    apply B.pairingDol_flip_injective g hp hq
    apply LinearMap.ext
    intro u
    rw [forgetIso_apply,forgetIso_apply,LinearMap.flip_apply,LinearMap.flip_apply,
      ← pairingSupport_discard,← pairingSupport_discard]
    exact DFunLike.congr_fun hxy u

omit [MeasurableSpace X] [BorelSpace X] in
include g in
theorem finite_supported_quotient (C : Cover P) (L : CompactExhaustion X) (p q : ℕ) :
    FiniteDimensional ℂ (C.topDolC p q L) ∧ T2Space (C.topDolC p q L) := by
  obtain ⟨_,_⟩ := finite_quotient g C p q
  have h := C.discard_bijective b p q L
  exact ⟨Module.Finite.equiv (LinearEquiv.ofBijective (C.discardCL p q L).toLinearMap h).symm,
    T2Space.of_injective_continuous h.1 (C.discardCL p q L).continuous⟩

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
