module

public import ANNS.ChapterIII.BumpSiteHull

/-! # ANNS III.2.181. Simultaneous approximation on the common part of a bump -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support
open Oka.Grauert.Convexity
variable {D : Set X} {u v w : X → ℂ} {a : Atlas A}
variable {v₀ : X → ℝ}
open Metric
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (p : Atlas A)
include p

theorem approximates_on_stein (s : SteinOpen A V) (m : U ≤ V)
    (o : ∀ K : Set V, IsCompact K → K ⊆ Open.down V U →
      (onOpen A V).hull K ⊆ Open.down V U) : Approximates A U V := by
  refine ⟨m,?_⟩
  intro u l K k i D d j b g r hr
  have k₀ : IsCompact ((Subtype.val : V → X) ⁻¹' K) := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rwa [image_preimage_eq_of_subset (show K ⊆ range (Subtype.val : V → X) from
      fun x hx => ⟨⟨x,m (i hx)⟩,rfl⟩)]
  have d₀ := d.preimage (f := (Subtype.val : V → X)) Subtype.val_injective.injOn
  have a₀ : Atlas (onOpen A V) := (AnalyticSpace.OpenPart.space
    (X := AnalyticSpace.ofReduced p) V).atlas
  let : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  obtain ⟨t,c,e⟩ := approximate_with_points a₀ s k₀ (o _ k₀ (fun _ hx => i hx)) d₀
    (Set.disjoint_left.mpr fun _ h q => Set.disjoint_left.mp b h q)
    (on_open V l) (fun y => g y.val) hr
  obtain ⟨w,h,f⟩ := from_open t
  refine ⟨w,h,fun x hx => ?_,fun x hx => ?_⟩
  · have v := c ⟨x,m (i hx)⟩ hx
    rwa [← f] at v
  have v := e ⟨x,j hx⟩ hx
  rwa [← f] at v

theorem approximates_site (s : Site A) (m : s.Good v₀) (o : s.Describes v₀ U) :
    Approximates A (U ⊓ s.dom) s.dom := by
  apply approximates_on_stein p s.b.stein inf_le_right
  intro K k i x hx
  exact ⟨site_hull s m o k (fun y hy => (i hy).1) hx,x.property⟩

theorem approximates_overlap (s : Site A) (m : s.Good v₀) (o : s.Describes v₀ U)
    (j : U ≤ V) : Approximates A (U ⊓ (V ⊓ s.dom)) (V ⊓ s.dom) := by
  rw [← inf_assoc,inf_eq_left.mpr j]
  exact (approximates_site p s m o).shrink (inf_le_inf j le_rfl) inf_le_right

end ANNS.ChapterIII.Bumping.Runge
