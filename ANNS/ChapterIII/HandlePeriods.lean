module

public import ANNS.ChapterIII.BettiHodgeDiamond
public import ANNS.ChapterI.MonoDegreeOne
public import ANNS.ChapterI.SurfacePresentation

/-! # ANNS III.2.127. Hurewicz periods as complex-linear coordinates on ordinary first cohomology -/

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

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

open ANNS.AlgebraicTopology
open scoped ContinuousMap

variable {ι : Type} [PathConnectedSpace X] (x : X) (c : ι → Pi1 X x)

def periodMap : SingularCohomology X ℂ 1 →ₗ[ℂ] (ι → ℂ) where
  toFun z i := singularCohomologyComplexEquiv X ℂ 1 z (Hurewicz.map x (c i)).toAdd
  map_add' z w := by rw [map_add]; rfl
  map_smul' a v := by rw [map_smul]; rfl

def loopCharacters : SingularCohomology X ℂ 1 ≃ (Pi1 X x →* Multiplicative ℂ) :=
  (singularCohomologyComplexEquiv X ℂ 1).toEquiv.trans
    (ANNS.CousinData.Flat.characterEquiv x (Multiplicative ℂ)).symm

theorem period_eq_character (v : SingularCohomology X ℂ 1) (i : ι) :
    periodMap x c v i = (loopCharacters x v (c i)).toAdd := rfl

def periods (h : ∀ z : ι → Multiplicative ℂ,
    ∃! f : Pi1 X x →* Multiplicative ℂ, ∀ i, f (c i) = z i) :
    SingularCohomology X ℂ 1 ≃ₗ[ℂ] (ι → ℂ) := by
  apply LinearEquiv.ofBijective (periodMap x c)
  constructor
  · intro v w he
    apply (loopCharacters x).injective
    exact (h (fun i ↦ loopCharacters x v (c i))).unique (fun _ ↦ rfl)
      (fun i ↦ congrArg Multiplicative.ofAdd (congrFun he.symm i))
  · intro z
    obtain ⟨f,hf,_⟩ := h (fun i ↦ Multiplicative.ofAdd (z i))
    refine ⟨(loopCharacters x).symm f,funext fun i ↦ ?_⟩
    rw [period_eq_character,Equiv.apply_symm_apply,hf]
    rfl

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
