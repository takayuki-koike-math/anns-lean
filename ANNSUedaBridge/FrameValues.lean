module

public import ANNSUedaBridge.FrameSingleton

/-! # ANNS IV.8.7. Finite type is characterized by a unique nonzero obstruction value. -/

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


open Line.GlobalJet
variable {J : Type} {Ω : Set X} {m n : ℕ} {A : System C J Ω}
namespace System
variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C) (h : interior C = ∅)
include hr hc

theorem obs_values (s : (A.ueda h).JetSection C n) (hs : s.Generates) :
    (A.ueda h).obstructions A.covers n = {s.obs hs A.covers} :=
  Line.obs_singleton _ (sections_onto hr hc h ⟨s,hs⟩).2 s hs

theorem obstruction_values (ho : A.Order (n+1)) :
    (A.ueda h).obstructions A.covers n = {uedaObs h ho} :=
  obs_values hr hc h _ (orderFrame_generates h ho)

theorem obstruction_characterization (A : System C J Ω) (n : ℕ) :
    A.FirstFailure h (n+1) ↔ ∃ u, u ≠ 0 ∧ (A.ueda h).obstructions A.covers n = {u} := by
  constructor
  · rintro ⟨_,hp,hf⟩
    obtain ⟨s,hs⟩ := hp n (Nat.lt_succ_self n)
    exact ⟨_, (obs_zero_iff hr hc h s hs).not.mpr hf,obs_values hr hc h s hs⟩
  rintro ⟨u,hu,e⟩
  obtain ⟨s,hs,_⟩ := show u ∈ (A.ueda h).obstructions A.covers n from by rw [e];rfl
  refine ⟨Nat.succ_pos _,fun m hm => ⟨s.cut (Nat.le_of_lt_succ hm),s.cut_generates _ hs⟩,?_⟩
  intro ht
  have hz := (Line.zero_mem_obstructions A.covers).mpr ht
  rw [e] at hz
  exact hu (Eq.symm hz)

omit hr in
theorem type_iff_singleton (hs : Smooth C) (ha : A.Order 1) (n : ℕ) :
    FiniteType C (n+1) ↔ ∃ u, u ≠ 0 ∧ (A.ueda h).obstructions A.covers n = {u} :=
  (first_nontrivial h hs hc ha (n+1)).trans
    (obstruction_characterization (hs.reduced hc.isClosed) hc h A n)

end System

end
end ANNS.ChapterIV.SmoothCurve
