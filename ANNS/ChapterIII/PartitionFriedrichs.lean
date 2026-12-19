module

public import ANNS.ChapterIII.ScalarPartitionSum
public import ANNS.ChapterIII.ChernFriedrichs

/-! # ANNS III.2.107. Passage from the local Friedrichs calculation to arbitrary compact cutoffs -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

namespace ChernPart

variable {g h} {l : ℕ} (T : ChernPart g h p q k l)

variable (c : Cutoff P)

theorem cutoff_D : Friedrichs.Local T.toPair (scalarMap g h c.toMultiplier k l) := by
  obtain ⟨ι,hι,d,W,he⟩ := c.split b
  rw [scalar_sum g h k l _ (fun i ↦ (W i).small.toMultiplier) he]
  exact local_sum _ _ fun i _ ↦ T.local_D (W i)

theorem cutoff_B : Friedrichs.Local T.toPair.dual (scalarMap g h c.toMultiplier p q) := by
  obtain ⟨ι,hι,d,W,he⟩ := c.split b
  rw [scalar_sum g h p q _ (fun i ↦ (W i).small.toMultiplier) he]
  exact local_sum _ _ fun i _ ↦ T.local_B (W i)

theorem cutoff_joint {i j : ℕ} (S : ChernPart g h i j p q) :
    Friedrichs.Local (T.toPair.joint S.toPair.dual rfl)
      (both (scalarMap g h c.toMultiplier k l) (scalarMap g h c.toMultiplier i j)) := by
  obtain ⟨ι,hι,d,W,he⟩ := c.split b
  rw [scalar_sum g h k l _ (fun r ↦ (W r).small.toMultiplier) he,
    scalar_sum g h i j _ (fun r ↦ (W r).small.toMultiplier) he,both_sum]
  exact local_sum _ _ fun r _ ↦ T.local_joint (W r) S

end ChernPart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
