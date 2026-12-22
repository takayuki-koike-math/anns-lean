module

public import ANNS.ChapterIII.UnitaryPresentation
public import ANNS.ChapterIII.BundleBaseChange
public import ANNS.ChapterIII.UnitaryNormalForm

/-! # ANNS III.2.123. The Euclidean products in unitary frames define a smooth Hermitian metric -/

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

namespace IsUnitaryFlat
variable {P} (u : P.IsUnitaryFlat)

def patch (P : Presentation A V r) (i : P.I) (p : X) : P.Display :=
  P.display (A.chart p) (A.admits_chart p) (P.localFrame i)

abbrev pivot (P : Presentation A V r) (x : X) := patch P (P.cover x).choose x

theorem mem_pivot (P : Presentation A V r) (x : X) : x ∈ (pivot P x).base :=
  ⟨A.mem x,(P.cover x).choose_spec⟩

theorem preserves (U : Matrix (Fin r) (Fin r) ℂ) (hU : U ∈ unitaryGroup (Fin r) ℂ)
    (v w : H r) : OneOne.h 1 (U *ᵥ v) (U *ᵥ w) = OneOne.h 1 v w := by
  have he : Uᴴ * U = 1 := hU.1
  rw [← OneOne.h_pull,OneOne.pull,transpose_one,mul_one,he,transpose_one]

include u in
theorem agrees {i j : P.I} (hi : x ∈ P.U i) (hj : x ∈ P.U j) (p q : X) (v w : V x) :
    (patch P i p).euclidean x v w = (patch P j q).euclidean x v w := by
  change OneOne.h 1 ((P.localFrame i).read x v) ((P.localFrame i).read x w) =
    OneOne.h 1 ((P.localFrame j).read x v) ((P.localFrame j).read x w)
  rw [P.read_localFrame hi,P.read_localFrame hi,P.read_localFrame hj,P.read_localFrame hj]
  have ht := preserves _ (u.unitary hi hj) (P.read j x v) (P.read j x w)
  rwa [P.transition_apply hi hj,P.transition_apply hi hj,P.write_read hj,P.write_read hj] at ht

include u in
theorem smooth (a : P.Display) (i j : Fin r) :
    ContDiffOn ℝ ∞ (fun z ↦ (pivot P (a.e.symm z)).euclidean (a.e.symm z)
      (a.basisVector (a.e.symm z) i) (a.basisVector (a.e.symm z) j)) a.domain := by
  intro z hz
  let b := pivot P (a.e.symm z)
  have hb : a.e.symm z ∈ b.base := mem_pivot _ _
  apply ContDiffAt.contDiffWithinAt
  apply (b.euclidean_smooth a hz hb i j).congr_of_eventuallyEq
  filter_upwards [(a.e.continuousAt_symm hz.1).eventually (b.base.isOpen.eventually_mem hb)]
    with y hy
  exact u.agrees (P.cover (a.e.symm y)).choose_spec (b.valid hy) _ _ _ _

def metric : P.Metric where
  form x := (pivot P x).euclidean x
  symm x := (pivot P x).euclidean_symm x
  pos x := (pivot P x).euclidean_pos (mem_pivot P x)
  smooth := u.smooth

end IsUnitaryFlat

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
