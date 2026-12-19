module

public import ANNS.ChapterIII.HarmonicLefschetz

/-! # ANNS III.2.126. The global unit of the trivial holomorphic line as a harmonic (0,0)-form -/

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

open Dolbeault

def scalarOne (A : Atlas X) : (ProductBundle.bundle A 1).HolSections ⊤ := by
  refine ⟨fun _ ↦ (1 : H 1),?_⟩
  apply ((ProductBundle.bundle A 1).section_criterion _ (fun _ ↦ (1 : H 1)) (fun _ ↦ rfl)).mpr
  exact fun _ _ ↦ ProductBundle.good_iff.mpr (good_const _)

def unit (A : Atlas X) : (ProductBundle.bundle A 1).MixedForm ⊤ :=
  let P := ProductBundle.bundle A 1
  P.asMixed ⊤ 0 0 (P.functionEncoding.toForm ⊤ (scalarOne A))

theorem unit_type (A : Atlas X) :
    (ProductBundle.bundle A 1).ofDegree 0 0 (unit A).val :=
  ((ProductBundle.bundle A 1).functionEncoding.toForm ⊤ (scalarOne A)).property.2

theorem unit_ne_zero (A : Atlas X) [Nonempty X] : unit A ≠ 0 := by
  let P := ProductBundle.bundle A 1
  intro e
  have he : scalarOne A = 0 := P.functionEncoding.toForm_injective ⊤
    (P.asMixed_injective ⊤ 0 0 (e.trans (by rw [map_zero,map_zero])))
  obtain ⟨x⟩ := ‹Nonempty X›
  exact one_ne_zero (α := ℂ) (congrArg (fun v : P.HolSections ⊤ ↦ v.val ⟨x,trivial⟩ 0) he)

variable [T2Space X] [CompactSpace X]
theorem unit_harmonic : box g (IsUnitaryFlat.trivial A 1).metric ⊤ (unit A) = 0 := by
  let P := ProductBundle.bundle A 1
  apply (anti_kernel g _ (unit A)).mpr
  refine ⟨?_,antiDag_zero g _ (v := unit A) (unit_type A)⟩
  have e : P.dbar ⊤ 0 0 (P.functionEncoding.toForm ⊤ (scalarOne A)) = 0 :=
    (P.functionEncoding.kernelEquiv ⊤ (scalarOne A)).property
  exact (anti_typed (P.functionEncoding.toForm ⊤ (scalarOne A))).trans
    ((congrArg (P.asMixed ⊤ 0 1) e).trans (map_zero _))

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
