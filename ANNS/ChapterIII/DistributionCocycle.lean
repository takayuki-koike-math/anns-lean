module

public import ANNS.ChapterIII.DistributionColumn

/-! # ANNS III.2.114. The cocycle law by transposition, including restriction to an arbitrary open -/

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


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction

namespace Display

variable (a b c : P.Display)

theorem transformCurrent_comp (hab : a.base ≤ b.base) (hbc : b.base ≤ c.base)
    (S : DistributionColumn c.domain r) :
    a.transformCurrent b hab (b.transformCurrent c hbc S) =
      a.transformCurrent c (hab.trans hbc) S := by
  funext i
  apply action_ext
  intro φ v
  simp only [transformCurrent_action]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← map_sum,a.send_comp b c]

theorem transformCurrent_self (S : DistributionColumn a.domain r) :
    a.transformCurrent a le_rfl S = S := by
  funext i
  apply action_ext
  intro φ v
  rw [a.transformCurrent_action,Finset.sum_eq_single i]
  · simp [send_self]
  · intro j _ hj
    simp [send_self,Ne.symm hj]
  simp

theorem transformCurrent_cut (T : Opens X) (S : DistributionColumn a.domain r) (i : Fin r) :
    (a.cut T).transformCurrent a (a.cut_le T) S i =
      restrict (a.cut_domain_le T) (S i) := by
  apply action_ext
  intro φ v
  rw [transformCurrent_action,restrict_action,Finset.sum_eq_single i]
  · simp [send_cut]
  · intro j _ hj
    simp [send_cut,Ne.symm hj]
  simp

end Display

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
