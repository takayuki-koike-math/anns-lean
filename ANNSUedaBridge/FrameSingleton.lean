module

public import ANNSUedaBridge.FrameTwist

/-! # ANNS IV.8.7. Independence of the chosen lower frame when units lift. -/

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

open GlobalJet

namespace Presentation
variable (L : Presentation s I) (u : (Space C (n+1))ˣ)

def twist : Presentation (s.twist (unitRestriction C n u).val) I where
  domain := L.domain
  total := L.total
  lift i := (L.lift i).twist u

theorem twist_obs : (L.twist u).obs = L.obs := by
  have he : (L.twist u).cycle.val = L.cycle.val :=
    funext fun i => funext fun j => funext fun p => funext fun hi => funext fun hj =>
      (L.lift i).twist_error (L.lift j) u p hi hj
  have eq : ∀ a b : Cycle (degree C n) L.domain, a.val = b.val → a = b := by
    rintro ⟨_,f,_,_⟩ ⟨_,g,_,_⟩ e
    cases e
    rfl
  exact congrArg (fun a : Cycle (degree C n) L.domain => a.cohomology) (eq _ _ he)

end Presentation

theorem obs_independent (hc : C ⊆ ⋃ i,U i) (hu : Surjective (unitRestriction C n))
    (s t : P.JetSection C n) (hs : s.Generates) (ht : t.Generates) :
    s.obs hs hc = t.obs ht hc := by
  obtain ⟨a,ha,rfl⟩ := s.transitive hc hs t ht
  obtain ⟨u,he⟩ := hu ha.unit
  have e : (unitRestriction C n u).val = a := congrArg Units.val he
  subst a
  let L := (s.local_lifts hs hc).some
  exact (L.twist_obs u).symm.trans ((L.twist u).independent _)

theorem obs_singleton (hc : C ⊆ ⋃ i,U i) (hu : Surjective (unitRestriction C n))
    (s : P.JetSection C n) (hs : s.Generates) :
    P.obstructions hc n = {s.obs hs hc} := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact obs_independent hc hu t s ht hs
  rintro rfl
  exact ⟨s,hs,rfl⟩

end Line

end
end ANNS.ChapterIV.SmoothCurve
