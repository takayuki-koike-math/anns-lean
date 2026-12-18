module

public import ANNS.ChapterIII.ManifoldAnalyticSet
public import ANNS.ChapterIII.ManifoldIdealStalk
public import ANNS.ChapterIII.PointVanishing

/-! # ANNS III.2.27. Equations on actual open sets and the full ideal of functions vanishing on them -/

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
variable {U V W : Opens X} {S T : Set X}

def zeros {r : ℕ} (s : Fin r → A.Ring U) : Set X :=
  {x | ∃ hx : x ∈ U, ∀ i, (s i).val ⟨x,hx⟩ = 0}

theorem zeros_iff {r : ℕ} (s : Fin r → A.Ring U) (hx : x ∈ U) :
    x ∈ zeros s ↔ ∀ i, (s i).val ⟨x,hx⟩ = 0 :=
  ⟨fun h ↦ h.choose_spec,fun h ↦ ⟨hx,h⟩⟩

/-- Definition III.2.27 is definitionally Oka's finite local zero-set condition. -/
theorem definition_2_27 : A.AnalyticSubset S ↔
    ∀ p : X, ∃ U : Opens X, p ∈ U ∧ ∃ (r : ℕ) (s : Fin r → A.Ring U),
      ∀ y : U, y.val ∈ S ↔ ∀ i, (s i).val y = 0 := Iff.rfl

theorem formula_154 : A.AnalyticSubset S ↔
    ∀ p : X, ∃ U : Opens X, p ∈ U ∧ ∃ (r : ℕ) (s : Fin r → A.Ring U),
      S ∩ (U : Set X) = zeros s := by
  rw [definition_2_27]
  refine forall_congr' fun p ↦ exists_congr fun U ↦ and_congr_right' (exists_congr fun r ↦
    exists_congr fun s ↦ ?_)
  constructor
  · intro h
    ext x
    exact ⟨fun h' ↦ ⟨h'.2,(h ⟨x,h'.2⟩).mp h'.1⟩,by
      rintro ⟨hx,e⟩; exact ⟨(h ⟨x,hx⟩).mpr e,hx⟩⟩
  · intro h y
    rw [← zeros_iff s y.property,← h,mem_inter_iff]
    exact (and_iff_left y.property).symm

theorem closed_of_analytic (h : A.AnalyticSubset S) : IsClosed S :=
  Oka.Stein.AnalyticSubset.closed h

theorem formula_155 (U : Opens X) :
    {s : A.Ring U | s ∈ (A.ideal S).obj (op U)} =
      {s | ∀ y : U, y.val ∈ S → s.val y = 0} := rfl

theorem generators_vanish {r : ℕ} {s : Fin r → A.Ring U}
    (h : S ∩ (U : Set X) = zeros s) (i : Fin r) :
    s i ∈ (A.ideal S).obj (op U) :=
  (mem_ideal _).mpr fun y hy ↦ (zeros_iff s y.property).mp
    (h ▸ (show y.val ∈ S ∩ (U : Set X) from ⟨hy,y.property⟩)) i

end Atlas

end ANNS.ChapterIII.ComplexGeometry
