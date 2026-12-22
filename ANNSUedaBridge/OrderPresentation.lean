module

public import ANNSUedaBridge.ObstructionClass
public import ANNSUedaBridge.JetClasses

/-! # ANNS IV.8.3. The canonical frame and its Čech representative. -/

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


open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J : Type} {Ω : Set X} {n : ℕ} {A : System C J Ω}
namespace System
variable [T2Space X] (h : interior C = ∅)

/-- The global frame at order n determined by the given order n+1 coordinates. -/
def orderFrame (ho : A.Order (n+1)) : (A.ueda h).JetSection C n := by
  refine ⟨fun i => 1,?_⟩
  intro i j p hi hj
  let q := Ideal.Quotient.mk (ideal C p.val ^ (n+1))
  have e : q (A.pGerm h i j p.val ⟨hi,hj⟩) = q 1 := Ideal.Quotient.eq.mpr
    (A.comparison_vanishes ⟨p.property,hi,hj⟩ h ho)
  change 1 = q (A.pGerm h i j p.val ⟨hi,hj⟩) * 1
  rw [e,map_one,mul_one]

theorem orderFrame_generates (ho : A.Order (n+1)) : (orderFrame h ho).Generates :=
  fun _ => isUnit_one

def orderPresentation (ho : A.Order (n+1)) : Line.Presentation (orderFrame h ho) J where
  domain := (A.ueda h).patches C
  total := top_unique (fun p _ => Opens.mem_iSup.mpr ((A.ueda h).covers_patches A.covers p))
  lift i := ⟨i,le_rfl,1,fun p => (lower p.val n).map_one⟩

def errorCycle (ho : A.Order (n+1)) :
    Cycle (degree C n) ((A.ueda h).patches C) := (orderPresentation h ho).cycle

theorem errorCycle_value (ho : A.Order (n+1)) (i j : J) (p : C)
    (hi : p ∈ (A.ueda h).patches C i) (hj : p ∈ (A.ueda h).patches C j) :
    (errorCycle h ho).val i j p hi hj = Ideal.Quotient.mk _ (A.pGerm h i j p.val ⟨hi,hj⟩) - 1 := by
  let q := Ideal.Quotient.mk (ideal C p.val ^ (n+1+1))
  change q (A.pGerm h i j p.val ⟨hi,hj⟩) * 1 * 1 - 1 = q _ - 1
  rw [mul_one,mul_one]

def uedaObs (ho : A.Order (n+1)) : (degree C n).HOne :=
  (orderFrame h ho).obs (orderFrame_generates h ho) A.covers

theorem uedaObs_eq (ho : A.Order (n+1)) :
    uedaObs h ho = (errorCycle h ho).cohomology :=
  (orderFrame h ho).obs_eq _ _ (orderPresentation h ho)

theorem uedaObs_zero (ho : A.Order (n+1)) :
    uedaObs h ho = 0 ↔ (orderFrame h ho).Lifts :=
  (orderFrame h ho).lemma_6_8 _ _

end System

end
end ANNS.ChapterIV.SmoothCurve
