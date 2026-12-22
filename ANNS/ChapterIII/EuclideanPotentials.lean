module

public import ANNS.ChapterIII.DomainExhaustion
public import ANNS.ChapterIII.PshStrictEmbedding

/-! # ANNS §2.10. Smoothness and strict positivity in Euclidean coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1840000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Plurisubharmonic.Space Oka.Grauert Filter
variable {l : ℕ∞ω} {x : Ω}

theorem restriction_chart {X : Type} [TopologicalSpace X]
    (A : Oka.Stein.Functions X) (P : Opens X) :
    Oka.Grauert.Chart (onOpen A P) A Subtype.val := by
  refine ⟨P.isOpen.isOpenEmbedding_subtypeVal,?_,?_⟩
  · intro V W hv u
    have i : Oka.Stein.Open.up P V ≤ W := by
      rintro _ ⟨x,hx,rfl⟩
      exact hv hx
    exact ⟨Oka.Transfer.ρ A.R i u,fun y _ =>
      A.res i ⟨y.val.val,(Oka.Stein.Open.up_mem P y.val).mpr y.property⟩ u⟩
  · exact fun V u => ⟨Oka.Stein.Open.up P V,u,rfl,fun _ _ => rfl⟩

def euclidean_patch (x : Ω) : Space.Patch (OkaSpace.euclideanFunctions Ω) x :=
  ⟨⊤,trivial,n,Subtype.val,(restriction_chart _ ⊤).presentation
    (OkaSpace.euclidean_presentation Ω)⟩

/-- Express a real-valued function in ambient coordinates, with arbitrary
    values outside the open set. -/
def ambient (w : Ω → ℝ) (z : H n) : ℝ := if j : z ∈ Ω then w ⟨z,j⟩ else 0

theorem ambient_val (w : Ω → ℝ) (x : Ω) : ambient w x.val = w x :=
  dite_eq_left x.property

theorem ambient_eq {w : Ω → ℝ} {g : H n → ℝ}
    (e : w =ᶠ[𝓝 x] g ∘ (euclidean_patch x).j) :
    ambient w =ᶠ[𝓝 x.val] g := by
  rw [← Ω.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x]
  exact eventually_map.mpr (e.mono (fun y hy => (ambient_val w y).trans hy))

theorem ambient_smooth {w : Ω → ℝ}
    (s : CkOn (Potentials.base (OkaSpace.euclidean Ω)) l w univ) :
    ContDiffOn ℝ l (ambient w) Ω := by
  have h := (Potentials.same_reduced (OkaSpace.euclidean Ω)
    (OkaSpace.euclidean_reduced Ω)).iff_on.mp s
  intro z hz
  let x : Ω := ⟨z,hz⟩
  obtain ⟨S,g,o,t,b,e⟩ :=
    (in_any (stable_smooth l) (euclidean_patch x)).mp (h x trivial)
  have j : ContDiffAt ℝ l g x.val := ContDiffOn.contDiffAt b (o.mem_nhds t)
  exact (j.congr_of_eventuallyEq (ambient_eq (x := x) (g := g) e)).contDiffWithinAt

theorem ambient_strict {w : Ω → ℝ}
    (s : CkStrictOn (Potentials.base (OkaSpace.euclidean Ω)) l w univ) :
    Strict.StrictOn Ω (Plane.ofReal (ambient w)) := by
  have h := (Potentials.same_reduced (OkaSpace.euclidean Ω)
    (OkaSpace.euclidean_reduced Ω)).iff_on.mp s
  intro z hz
  let x : Ω := ⟨z,hz⟩
  obtain ⟨S,g,o,t,b,e⟩ := (strict_joint_any (euclidean_patch x)).mp (h x trivial)
  have r := ambient_eq (x := x) (g := g) e
  exact (b.2 _ t).congr (r.symm.fun_comp (fun a : ℝ => (a : WithBot ℝ)))

theorem strict_of_complete (h : StronglyOneComplete (OkaSpace.euclidean Ω)) :
    StrictExhaustion Ω := by
  obtain ⟨w,k,e,p⟩ := h
  refine ⟨ambient w,ambient_smooth k,ambient_strict p,?_⟩
  rwa [show ambient w ∘ (Subtype.val : Ω → H n) = w from funext (ambient_val w)]

theorem domain_iff_strict : DomainConvex Ω ↔ StrictExhaustion Ω :=
  ⟨fun h => strict_of_complete (complete_of_stein _ (domain_iff_stein.mp h)),
    fun h => h.weak.convex⟩

theorem domain_iff_weak : DomainConvex Ω ↔ WeakExhaustion Ω :=
  ⟨fun h => (domain_iff_strict.mp h).weak,WeakExhaustion.convex⟩

end ANNS.ChapterIII.Cartan

