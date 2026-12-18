module

public import ANNS.ChapterIII.Ruckert

/-! # ANNS III.2.37. Analytic subsets and their vanishing ideals in intrinsic terms -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

def AnalyticSubset (R : LocRingSpC) (A : Set R.space) : Prop :=
  ∀ p : R.space, ∃ V : Opens R.space, p ∈ V ∧ ∃ (n : ℕ) (s : Fin n → Sections R.space V),
    ∀ y : V, y.val ∈ A ↔ ∀ i, R.value y (s i) = 0

theorem analytic_iff :
    AnalyticSubset R A ↔ ∀ p : R.space, ∃ V : Opens R.space, p ∈ V ∧
    ∃ (n : ℕ) (s : Fin n → Sections R.space V), A ∩ (V : Set R.space) = ZeroSet (R := R) s := by
  refine forall_congr' fun p ↦ exists_congr fun V ↦ and_congr_right' (exists_congr fun n ↦
    exists_congr fun s ↦ ⟨fun h ↦ ?_,fun h y ↦ ?_⟩)
  · ext y
    constructor
    · rintro ⟨hy,hv⟩
      exact ⟨hv,(h ⟨y,hv⟩).mp hy⟩
    rintro ⟨hv,h'⟩
    exact ⟨(h ⟨y,hv⟩).mpr h',hv⟩
  rw [← zeros_iff (R := R) _ y.property,← h,Set.mem_inter_iff]
  exact (and_iff_left y.property).symm

theorem atlas_iff {X : Type} [TopologicalSpace X] (C : Atlas X) {B : Set X} :
    AnalyticSubset C.object B ↔ C.AnalyticSubset B := by
  unfold AnalyticSubset
  rw [Atlas.definition_2_27]
  refine forall_congr' fun p ↦ exists_congr fun V ↦ and_congr_right'
    (exists_congr fun n ↦ exists_congr fun s ↦ forall_congr' fun y ↦ ?_)
  exact iff_congr Iff.rfl <| forall_congr' fun i ↦
    iff_of_eq (congrArg (· = 0) (Atlas.value (A := C) (s i) y))

theorem atlas_vanishing {X : Type} [TopologicalSpace X] (C : Atlas X) (B : Set X) :
    vanishing C.object B = C.vanishing B := by
  apply DefiningIdeal.ext_open
  intro V
  refine Ideal.ext fun s ↦ (vanishing_iff _).trans ?_
  exact forall_congr' fun y ↦ imp_congr_right fun _ ↦
    iff_of_eq (congrArg (· = 0) (Atlas.value (A := C) s y))

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
