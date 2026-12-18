module

public import Oka.FibreDimensionModification
public import Oka.FibreDimensionCodimension

/-! Sharp local codimension bounds for higher direct images and jumps of modifications. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

open Normalize

variable (u : IsModification f.hol)
include u

theorem mod_generic : GenericallyFinite f univ :=
  GenericallyFinite.of_dense (analytic_univ X.A) (main_dense u)
    (fun y hy => (main_single (f := f) y hy).finite)

theorem mod_jump (l : 0 < q) (hy : y ∈ jump f q) :
    localDim Y.A (jump f q) y + q + 1 ≤ localDim Y.A univ y := by
  rw [← jump_univ] at hy
  have e := jump_codim (analytic_univ X.A) (proper_univ u.proper) (mod_generic u) l hy
  rwa [jump_univ,Set.image_univ,Set.range_eq_univ.mpr u.onto] at e

theorem mod_higher {M : SheafOfModules.{0} X.R} (m : Coherent X.R M)
    (l : 0 < q) (hy : y ∈ moduleSupport ((image f q).obj M)) :
    localDim Y.A (moduleSupport ((image f q).obj M)) y + q + 1 ≤
      localDim Y.A univ y := by
  have e := higher_codim (analytic_univ X.A) (proper_univ u.proper)
    (mod_generic u) l m (subset_univ _) hy
  rwa [Set.image_univ,Set.range_eq_univ.mpr u.onto] at e

theorem mod_zero_at {M : SheafOfModules.{0} X.R} (m : Coherent X.R M)
    (l : 0 < q) (v : localDim Y.A univ y ≤ q) : y ∉ moduleSupport ((image f q).obj M) := by
  intro hy
  have t := support_in (proper_univ u.proper) m (subset_univ _) q hy
  have r := lower_at_jump (analytic_univ X.A) (proper_univ u.proper) (mod_generic u) l t
  rw [Set.image_univ,Set.range_eq_univ.mpr u.onto] at r
  exact (Nat.lt_succ_self q).not_ge (Nat.cast_le.mp (r.trans v))

theorem mod_zero {M : SheafOfModules.{0} X.R} (m : Coherent X.R M)
    (l : 0 < q) (v : Bounded Y.A univ q) :
    IsZero ((image f q).obj M) :=
  Leray.zero_support.mpr (eq_empty_of_forall_notMem fun y => mod_zero_at u m l (v y trivial))
end Oka.Grauert.AnalyticSpace.FibreDimension
