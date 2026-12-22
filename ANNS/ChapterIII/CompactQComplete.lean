module

public import ANNS.ChapterIII.CompactQCore
public import ANNS.ChapterIII.StrongCompleteStein
public import ANNS.ChapterIII.StrongBall

/-! # ANNS III.2.152. Strong 1-completeness and finite support of a compact complex space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1730000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity

open ComplexTangent Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.Space Set Filter
open scoped ContDiff Topology ComplexOrder
open Oka.Stein
variable {n m k q : ℕ} {s : Strength} {S T : Set (H n)} {f g : H n → ℝ} {z : H n}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {B : Functions Y} {x : X} {u : X → ℝ} {W : Set X}
open ANNS.ChapterII.Ringed ComplexGeometry ComplexGeometry.AnalyticGeometry
variable {C : Atlas X} {D : Atlas Y} {a : ComplexGeometry.Chart X} {b : ComplexGeometry.Chart Y}
variable {R : LocRingSpC} {v : R.space → ℝ} {U : Set R.space}
open Potentials Exhaustion
variable {K : Set R.space} {a : IsComplexSpace R}

theorem strong_one_stein (a : IsComplexSpace R) :
    QComplete a .strong 1 ↔ SteinSpace R :=
  (strong_one_complete a).trans (stein_iff a).symm

end ANNS.ChapterIII.QConvexity
