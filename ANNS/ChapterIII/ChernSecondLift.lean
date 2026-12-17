module

public import ANNS.ChapterIII.ChernFirstLift
public import ANNS.ChapterIII.RealChernClass
public import ANNS.ChapterIII.RealCechEvaluation

/-! # ANNS III.2.22. Real parts of the analytic logarithms compute the integer cocycle -/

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

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (L : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence
attribute [local instance] OrderedCech.has_ext

namespace LogCover

variable {L} (C : L.LogCover)

theorem read_smooth {f : X → ℝ} (hf : L.SmoothReal U f)
    (a : L.Display) (ha : x ∈ a.base) (hx : x ∈ U) :
    realAt hf.zeroForm a x = unitForm a.dim (f x : ℂ) := by
  let b : L.Inside U := ⟨a.cut U,a.cut_in U⟩
  have hz : a.e x ∈ b.val.domain := b.val.to_domain ⟨ha,hx⟩
  change evaluate b.val.domain (a.e x) (Connection.scalar _ (hf.complex.read b)) = _
  rw [scalar_eval,hf.complex.read_eq b hz]
  exact congrArg (fun y ↦ unitForm a.dim (f y : ℂ)) (a.e.left_inv (a.source ha))

def realCoefficient (a : L.Display) : ℂ →+ Bidegree.Alg a.dim :=
  (unitForm a.dim).toAddMonoidHom.comp (Complex.ofRealHom.toAddMonoidHom.comp
    Complex.reCLM.toLinearMap.toAddMonoidHom)

theorem edge_evaluate (t : Fin 2 → C.I) (a : L.Display) (ha : x ∈ a.base)
    (hx : x ∈ C.pair t) :
    RealCech.ev C.secondLift t a x = realCoefficient a (ExponentialSequence.ev C.logs t x) := by
  change realAt (C.holomorphic t).real.zeroForm a x = _
  rw [read_smooth _ _ ha hx,ExponentialSequence.ev_of_mem _ _ hx]
  exact congrArg (realCoefficient a) (C.value_eq t ⟨x,hx⟩)

theorem second_lift (z : Comparison.A (GX X ℤ) C.W 2)
    (he : cm C.W (incl X) 2 z = Comparison.d (scalars X) C.W 1 C.logs) :
    cm C.W L.constants 2 (cm C.W (integersReal X) 2 z) =
      Comparison.d (L.realSheaf 0) C.W 1 C.secondLift := by
  funext t
  apply real_ext
  intro a x ha hx
  let c : RealSections (meet C.W t) := cm C.W (integersReal X) 2 z t
  let hf : L.SmoothReal _ _ := SmoothReal.of_local (extended_local c)
  change realAt hf.zeroForm a x =
    RealCech.ev (Comparison.d (L.realSheaf 0) C.W 1 C.secondLift) t a x
  rw [read_smooth hf a ha hx,extended_eq c hx,RealCech.ev_diff C.secondLift t a x ha hx]
  have hn : realCoefficient a (ExponentialSequence.ev (cm C.W (incl X) 2 z) t x) =
      unitForm a.dim (c.val ⟨x,hx⟩ : ℂ) := by
    rw [ExponentialSequence.ev_of_mem _ _ hx]
    change unitForm a.dim (((((z t).val ⟨x,hx⟩ : ℤ) : ℂ).re : ℝ) : ℂ) =
      unitForm a.dim ((((z t).val ⟨x,hx⟩ : ℤ) : ℝ) : ℂ)
    rw [Complex.intCast_re]
  rw [← hn,he,ExponentialSequence.ev_diff C.logs t x hx,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul,C.edge_evaluate _ a ha (meet_le C.W i.succAbove t hx)]

end LogCover


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
