module

public import ANNS.ChapterIII.ExhaustionPatchChange

/-! # ANNS III.2.185. Prescribing one quadratic germ inside an arbitrary neighbourhood -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1380000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter ComplexTangent Plurisubharmonic Plurisubharmonic.Space
open scoped Topology ContDiff
variable {X : Type} [TopologicalSpace X] {A : Oka.Stein.Functions X}
variable {x : X} {U W : Opens X} {L : Set X}
variable {f g : X → ℝ}
open Strict

theorem small_change (u : PositiveAt A f x) (l : ∀ y, 5 ≤ f y) (s : x ∈ U) :
    ∃ (W : Opens X) (K : Set X) (g : X → ℝ), W ≤ U ∧ Change A f x W K g := by
  obtain ⟨a,S,F,o,p,⟨b,c⟩,e⟩ := u.strict
  obtain ⟨T,G,i,y,d,w⟩ := (in_any (stable_smooth ∞) a).mp u.smooth
  let P (z : X) := z ∈ U ∧ f z = F (a.j z) ∧ f z = G (a.j z)
  have n : ∀ᶠ z in 𝓝 x, P z := (U.isOpen.eventually_mem s).and (e.and w)
  obtain ⟨Ω,h,_,j,V,q,t,k,r⟩ := a.window n ((o.inter i).mem_nhds ⟨p,y⟩)
  let M := ANNS.RegularizedMax.standardProfile.toKernel (show (0:ℝ) < 1 by norm_num)
  obtain ⟨W,K,g,m,v⟩ := apply_patch M (a.cut q t) h k
    (d.mono (j.trans inter_subset_right)) (b.mono (j.trans inter_subset_left))
    (fun z hz => c z (j hz).1) (fun z hz => (r z hz).2) l
  exact ⟨W,K,g,fun z hz => (r z (m hz)).1,v⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
