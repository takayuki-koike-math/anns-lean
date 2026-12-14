module

public import ANNS.ChapterI.CechDeRhamGeneralRefinement
public import Mathlib.Analysis.Convex.Contractible

/-! # I.8.54: an automatic comparison for every Euclidean open domain

All positive-radius balls contained in the domain form an actual good
cover. Finite nonempty intersections are convex and hence contractible.
The all-degree comparison therefore needs no supplied cover, contraction,
partition, primitive or triangulation. The empty domain is included.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.CechDeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Opens E)

def BallIndex := {z : E × ℝ // 0 < z.2 ∧ Metric.ball z.1 z.2 ⊆ W}

def ballCover (i : BallIndex W) : Opens E := ⟨Metric.ball i.val.1 i.val.2,Metric.isOpen_ball⟩

omit [NormedSpace ℝ E] in
theorem ballCover_ambient : ambient (ballCover W)=W := by
  apply le_antisymm
  · intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    exact i.property.2 hi
  · intro x hx
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp W.isOpen x hx
    exact Opens.mem_iSup.mpr ⟨⟨(x,r),hr,hball⟩,Metric.mem_ball_self hr⟩

theorem ballCover_intersection_convex (m : ℕ) (t : Fin (m+1) → BallIndex W) :
    Convex ℝ (intersection (ballCover W) t : Set E) := by
  intro x hx y hy a b ha hb hab i
  exact (convex_ball (t i).val.1 (t i).val.2) (hx i) (hy i) ha hb hab

theorem ballCover_contractible (m : ℕ) (t : Fin (m+1) → BallIndex W)
    (ht : (intersection (ballCover W) t : Set E).Nonempty) :
    ContractibleSpace (intersection (ballCover W) t) :=
  (ballCover_intersection_convex W m t).contractibleSpace ht

def ballCoverRefinement (V : Opens E) (h : W ≤ V) : Refinement (ballCover V) (ballCover W) where
  index i := ⟨i.val,i.property.1,Subset.trans i.property.2 h⟩
  subset _ := le_rfl

variable {F : Type*} [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

def openBallComparison (m : ℕ) : OpenDeRham.Cohomology (F := F) W m ≃ₗ[ℂ]
    ConstantCohomology (F := F) (ballCover W) m := by
  have e := deRhamCechEquiv (F := F) (ballCover W) (ballCover_contractible W) m
  rw [ballCover_ambient] at e
  exact e

end ANNS.CechDeRham
