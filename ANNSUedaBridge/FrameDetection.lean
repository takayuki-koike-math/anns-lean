module

public import ANNSUedaBridge.FrameEvery
public import ANNSUedaBridge.OrderLeading

/-! # ANNS IV.8.7. Detection of finite type by the actual conormal cohomology class. -/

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

/-- Once any lower-order frame has been fixed, its obstruction tests
unrestricted triviality at the next order for the Ueda comparison. -/
theorem obs_zero_iff (s : (A.ueda h).JetSection C n) (hs : s.Generates) :
    s.obs hs A.covers = 0 ↔ (A.ueda h).JetTrivial C (n+1) := by
  rw [s.lemma_6_8]
  exact ⟨fun ⟨t,ht,_⟩ => ⟨t,ht⟩,fun ht => all_of_next hr hc h ht s hs⟩

theorem raise_iff (ho : A.Order (n+1)) :
    A.Attains (n+1+1) ↔ uedaObs h ho = 0 :=
  ((reduced_lemma_8_3 hr hc h (ho.mono (Nat.succ_pos _)) (n+1)).symm.trans
    (obs_zero_iff hr hc h _ (orderFrame_generates h ho)).symm)

theorem first_iff_obs (ho : A.Order (n+1)) :
    A.FirstFailure h (n+1) ↔ uedaObs h ho ≠ 0 := by
  have hs := orderFrame_generates h ho
  have h0 : (A.ueda h).JetTrivial C n := ⟨_,hs⟩
  rw [firstFailure_iff h hr hc (ho.mono (Nat.succ_pos _)),raise_iff hr hc h ho]
  exact ⟨fun f => f.2.2, fun f => ⟨Nat.succ_pos _,
    (reduced_lemma_8_3 hr hc h (ho.mono (Nat.succ_pos _)) n).mp h0,f⟩⟩

omit hr in
theorem type_iff_obs (hs : Smooth C) (ho : A.Order (n+1)) :
    FiniteType C (n+1) ↔ uedaObs h ho ≠ 0 :=
  (first_nontrivial h hs hc (ho.mono (Nat.succ_pos _)) _).trans
    (first_iff_obs (hs.reduced hc.isClosed) hc h ho)

omit hr in
theorem type_iff_conormal (hs : Smooth C) (ho : A.Order (n+1)) :
    FiniteType C (n+1) ↔ (conormalCycle h ho).cohomology ≠ 0 := by
  rw [type_iff_obs hc h hs ho,ne_eq,ne_eq,uedaObs_zero,conormalCycle_zero]

end System

end
end ANNS.ChapterIV.SmoothCurve
