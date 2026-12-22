module

public import ANNS.ChapterIII.NestedCurrentDisplays

/-! # ANNS III.2.114. Gluing coefficient columns on each display of an open cover -/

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

open LocalDolbeault.Patching

variable {ι : Type} (Q : ι → Opens X) (s : ∀ j,P.CurrentForm (Q j) p q)

def Agrees : Prop :=
  ∀ j k,P.restrictCurrent p q (inf_le_left (b := Q k)) (s j) =
    P.restrictCurrent p q (inf_le_right (a := Q j)) (s k)

theorem window_cover (ha : a.base ≤ iSup Q) :
    (a.domain : Set (H a.dim)) ⊆ ⋃ j,(a.window (Q j) : Set (H a.dim)) := by
  intro z hz
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (ha (a.from_domain hz))
  exact mem_iUnion.mpr ⟨j,hz.1,hz.2,hj⟩

theorem window_agrees (hs : Agrees Q s) (i : Fin r) (j k : ι) :
    restrict (inf_le_left (b := a.window (Q k))) (a.takeColumn (s j) i) =
      restrict (inf_le_right (a := a.window (Q j))) (a.takeColumn (s k) i) := by
  have e := congrArg (fun v ↦ a.takeColumn v i) (hs j k)
  rw [a.take_restrict,a.take_restrict] at e
  have aux {D : Opens (H a.dim)} (hD : D = a.window (Q j) ⊓ a.window (Q k))
      (hj : D ≤ a.window (Q j)) (hk : D ≤ a.window (Q k))
      (he : restrict hj (a.takeColumn (s j) i) = restrict hk (a.takeColumn (s k) i)) :
      restrict (inf_le_left (b := a.window (Q k))) (a.takeColumn (s j) i) =
        restrict (inf_le_right (a := a.window (Q j))) (a.takeColumn (s k) i) := by
    subst D
    exact he
  exact aux (a.window_inter _ _) _ _ e

theorem paste_column (hs : Agrees Q s) (ha : a.base ≤ iSup Q) :
    ∃ w : DistributionColumn a.domain r,
      (∀ i,w i ∈ forms (Current a.domain) a.dim p q) ∧
      ∀ j,(a.cut (Q j)).transformCurrent a (a.cut_le _) w = a.takeColumn (s j) := by
  choose w hw he using fun i ↦ paste_field (fun j ↦ a.cut_domain_le (Q j))
    (a.window_cover Q ha) (fun j ↦ a.takeColumn (s j) i)
    (fun j ↦ (s j).degree _ _ i) (a.window_agrees Q s hs i)
  refine ⟨w,hw,fun j ↦ ?_⟩
  funext i
  rw [a.transformCurrent_cut]
  exact he i j

theorem local_column_ext (ha : a.base ≤ iSup Q)
    {v w : DistributionColumn a.domain r}
    (he : ∀ j,(a.cut (Q j)).transformCurrent a (a.cut_le _) v =
      (a.cut (Q j)).transformCurrent a (a.cut_le _) w) : v = w := by
  funext i
  apply field_ext (fun j ↦ a.cut_domain_le (Q j)) (a.window_cover Q ha)
  intro j
  rw [← a.transformCurrent_cut,← a.transformCurrent_cut,he j]

end Display

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
