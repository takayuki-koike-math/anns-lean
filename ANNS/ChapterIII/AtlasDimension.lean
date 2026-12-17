module

public import ANNS.ChapterIII.ChartOverlap
public import ANNS.ChapterIII.LocalComplexModel
public import Mathlib.Topology.LocallyConstant.Basic

/-! # ANNS III.2.1. Intrinsic dimension and invariance on connected components -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

def dim (A : Atlas X) (x : X) := (A.chart x).dim

def Pure (A : Atlas X) (n : ℕ) : Prop := ∀ x, A.dim x = n

theorem dim_eq {a : Chart X} (ha : A.Admits a) (hx : x ∈ a.e.source) : A.dim x = a.dim :=
  (change_id (A.admits_chart x) ha).dimension
    ⟨_,overlap_mem (e := Homeomorph.refl X) (A.mem x) hx⟩

theorem dim_locallyConstant (A : Atlas X) : IsLocallyConstant A.dim :=
  (IsLocallyConstant.iff_exists_open _).mpr fun x ↦
    ⟨_,(A.chart x).e.open_source,A.mem x,fun _ hy ↦ dim_eq (A.admits_chart x) hy⟩

theorem dim_component (A : Atlas X) {y : X} (hy : y ∈ connectedComponent x) :
    A.dim x = A.dim y :=
  A.dim_locallyConstant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    mem_connectedComponent hy

theorem dim_connected (A : Atlas X) [PreconnectedSpace X] (x : X) : A.Pure (A.dim x) :=
  fun y ↦ A.dim_locallyConstant.apply_eq_of_preconnectedSpace y x

theorem Biholo.dim_eq (e : A.Biholo B) (x : X) : A.dim x = B.dim (e.e x) :=
  (change (A.admits_chart x) (B.admits_chart (e.e x)) e.toHomeomorph e.hol e.inv).dimension
    ⟨_,overlap_mem (e := e.toHomeomorph) (A.mem x) (B.mem _)⟩

theorem real_dim (A : Atlas X) (x : X) :
    Module.finrank ℝ (H (A.dim x)) = 2 * A.dim x := by
  rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex]
  simp [H]

theorem domain_pure (V : Opens (H n)) : (domain V).Pure n := fun _ ↦ rfl

theorem plain_pure (n : ℕ) : (plain n).Pure n := fun _ ↦ rfl

end Atlas

end ANNS.ChapterIII.ComplexGeometry
