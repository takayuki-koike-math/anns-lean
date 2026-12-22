module

public import ANNSUeda.Diophantine

/-! # ANNS IV.8.13. Ueda linearization in rank one on a complex surface. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


variable [T2Space X]
open Ueda.Manuscript (surfaceCartanCore_from_anns)
variable (hs : Smooth C) (hc : IsCompact C)

variable {J : Type} {Ω : Set X} {A : System C J Ω}

def Criterion (ha : A.Order 1) : Prop :=
  (∃ x : C, Finite (A.monodromy x).range) ∨
  ∃ d : Ordinary.EuclideanPicardMetric (Pic C), Arithmetic hs hc (ha.unitary hs hc) d

/-- ANNS IV.8.13, compact smooth curve in a complex surface. The two cases
are finite image of normal monodromy and the rank-one Diophantine inequality.
Use `theorem_8_13_ii_cover` to start with (323) on a covering. -/
theorem theorem_8_13 (hk : _root_.IsConnected C) (ha : A.Order 1)
    (hi : A.Infinite) (h : Criterion hs hc ha) : A.Linearizes ∧ A.Foliates := by
  rcases h with ⟨x,hf⟩ | ⟨d,hd⟩
  · exact (theorem_8_13_i hs hc hk ha hi x hf).1
  exact arithmetic_linearization hs hc hk (ha.unitary hs hc) d hd ha hi

theorem theorem_8_13_iff (hk : _root_.IsConnected C) (ha : A.Order 1)
    (h : Criterion hs hc ha) :
    (InfiniteType C ↔ A.Linearizes) ∧ (InfiniteType C ↔ A.Foliates) := by
  have f := fun h' => theorem_8_13 hs hc hk ha ((System.infinite_iff hs hc ha).mpr h') h
  exact ⟨⟨fun h' => (f h').1,fun h' => h'.infinite.infiniteType⟩,
    ⟨fun h' => (f h').2,fun h' => h'.infinite.infiniteType⟩⟩

theorem finite_type_iff_no_linearization (hk : _root_.IsConnected C) (ha : A.Order 1)
    (h : Criterion hs hc ha) :
    (∃ m,FiniteType C m) ↔ ¬ A.Linearizes :=
  (finite_iff ⟨J,Ω,A,ha⟩).trans (not_congr (theorem_8_13_iff hs hc hk ha h).1)

theorem torsion_criterion (hk : _root_.IsConnected C) (ha : A.Order 1)
    (ht : Torsion hs hc) : Criterion hs hc ha := by
  obtain ⟨p,hp⟩ := hk.nonempty
  exact Or.inl ⟨⟨p,hp⟩,(ha.monodromy_iff hs hc hk ⟨p,hp⟩).mp ht⟩

theorem finite_type_of_no_flat_system (hk : _root_.IsConnected C) (h1 : HasOrder C 1)
    (ht : Torsion hs hc)
    (hne : ¬ Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) : ∃ m,FiniteType C m := by
  obtain ⟨J,Ω,A,ha⟩ := h1
  exact (finite_type_iff_no_linearization hs hc hk ha (torsion_criterion hs hc hk ha ht)).mpr
    fun h => hne ((System.linearizes_iff hs hc ha).mp h)

end
end ANNS.ChapterIV.SmoothCurve
