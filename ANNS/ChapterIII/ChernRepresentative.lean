module

public import ANNS.ChapterIII.ChernSecondLift
public import ANNS.ChapterIII.CechDeRhamTwo

/-! # ANNS III.2.22. The real first Chern class in degree two -/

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

variable [T2Space X] [ParacompactSpace X]

namespace LogCover

variable {L} (C : L.LogCover) (h : L.Metric)

include C in
theorem comparison : L.deRhamTwo (h.realClass ⊤) = L.realC1 := by
  obtain ⟨z,hz,he,hk⟩ := C.c1_real
  rw [← hk,cl_cm]
  exact L.cech_deRham_two C.total (h.chernCocycle ⊤) _ _ (C.firstLift h)
    C.secondLift (C.first_lift h) (C.lift_difference h) (C.second_lift z he)

end LogCover

namespace Metric

variable {L} (h h' : L.Metric)

/-- Proposition III.2.22. The class of (i/2π)Θ in the real de Rham quotient
maps to the image over ℝ of the class defined by II.3.86. -/
theorem proposition_2_22 : L.deRhamTwo (h.realClass ⊤) = L.realC1 := by
  obtain ⟨C⟩ := L.logarithms
  exact C.comparison h

theorem realC1_representative :
    L.deRhamTwo.symm L.realC1 = L.drClass ⊤ 2 (h.chernCocycle ⊤) :=
  L.deRhamTwo.symm_apply_eq.mpr h.proposition_2_22.symm

theorem comparison_independent :
    L.deRhamTwo (h.realClass ⊤) = L.deRhamTwo (h'.realClass ⊤) := by
  rw [h.mini_2_21 h' ⊤]

end Metric


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
