module

public import ANNSUedaBridge.ObstructionExistence

/-! # ANNS IV.6.8. The fixed-frame obstruction and its exact interpretation. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
namespace Line
variable {m n : ℕ} {I J K H : Type} {U : J → Set X} {P : Line U}

open InfinitesimalLayer
variable {s : P.JetSection C n}

namespace JetSection
variable (s : P.JetSection C n) (hs : s.Generates) (hc : C ⊆ ⋃ i,U i)

include hs hc in
theorem local_lifts : Nonempty (Presentation s C) := by
  obtain ⟨L,h⟩ := s.lifts (s.nonvanishing hs) hc
  exact ⟨L.present h⟩

/-- Obs_(n+1)(P,s), in sheaf cohomology on the center. -/
def obs (hs : s.Generates) (hc : C ⊆ ⋃ i,U i) : (degree C n).HOne :=
  (s.local_lifts hs hc).some.obs

theorem obs_eq (L : Presentation s I) : s.obs hs hc = L.cycle.cohomology :=
  Presentation.independent _ L

/-- ANNS IV.6.8, for an arbitrary line on an open cover of a subset of a complex
surface with the vanishing-ideal filtration. Compactness is unnecessary. -/
theorem lemma_6_8 : s.obs hs hc = 0 ↔
    ∃ t : P.JetSection C (n+1), t.Generates ∧ t.cut (Nat.le_succ n) = s :=
  (s.local_lifts hs hc).some.zero_iff hc

end JetSection

/-- Possible obstruction classes as the specified lower-order frame varies. -/
def obstructions (P : Line U) (hc : C ⊆ ⋃ i,U i) (n : ℕ) : Set (degree C n).HOne :=
  {x | ∃ (s : P.JetSection C n) (hs : s.Generates),s.obs hs hc = x}

theorem zero_mem_obstructions (hc : C ⊆ ⋃ i,U i) :
    0 ∈ P.obstructions hc n ↔ P.JetTrivial C (n+1) := by
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨t,ht,_⟩ := (s.lemma_6_8 hs hc).mp h
    exact ⟨t,ht⟩
  rintro ⟨t,ht⟩
  let h := Nat.le_succ n
  exact ⟨t.cut h,t.cut_generates h ht,
    ((t.cut h).lemma_6_8 _ _).mpr ⟨t,ht,rfl⟩⟩

theorem frameLift_iff_zero (hc : C ⊆ ⋃ i,U i) :
    P.FrameLift C n ↔ ∀ x ∈ P.obstructions hc n, x = 0 := by
  constructor
  · rintro h _ ⟨s,hs,rfl⟩
    exact (s.lemma_6_8 hs hc).mpr (h s hs)
  intro h s hs
  exact (s.lemma_6_8 hs hc).mp (h _ ⟨s,hs,rfl⟩)

end Line

end
end ANNS.ChapterIV.SmoothCurve
