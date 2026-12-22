module

public import ANNSUeda.PullDefining

/-! # ANNS IV.8.13. Functoriality of exact flat systems for germs with a left inverse. -/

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


variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (ℂ × ℂ) Y]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y] {D : Set Y}
  {J K : Type} {Ω : Set X} {Ψ : Set Y} {F : X → Y} {G : Y → X}

namespace PairMap
variable (H : PairMap C D F G) (A : Cover C J Ω) (B : System D K Ψ)

def pull (A : Cover C J Ω) : System C K (⋃ i, H.patch B.toCover i) where
  toCover := H.pullCover B.toCover A
  transition i j x := B.transition i j (F x)
  locally_constant i j := by
    let S := H.patch B.toCover i ∩ H.patch B.toCover j
    have m : MapsTo F S (B.domain i ∩ B.domain j) :=
      fun _ h => ⟨h.1.2,h.2.2⟩
    have h : ContinuousOn F S := H.forward.continuousOn.mono
      (fun _ h => h.1.1)
    exact (B.locally_constant i j).comp_continuous
      (f := m.restrict F S (B.domain i ∩ B.domain j)) (h.domRestrict.codRestrict (fun x => m x.property))
  unit_norm i j x h := B.unit_norm i j _ ⟨h.1.2,h.2.2⟩
  cocycle i j k x h := B.cocycle i j k _ ⟨⟨h.1.1.2,h.1.2.2⟩,h.2.2⟩

theorem pull_linear (h : B.Linear) : (H.pull B A).Linear :=
  fun i j _ hx => h i j _ ⟨hx.1.2,hx.2.2⟩

variable [T2Space X]

theorem linearizes {A : System C J Ω} (hs : Smooth C) (hc : IsCompact C)
    (ha : A.Order 1) (h : B.Linear) (H : PairMap C D F G) : A.Linearizes := by
  have hp := H.pull_linear A.toCover B h
  obtain ⟨t,⟨R⟩⟩ := Gauge.exists_change hs hc ha (hp.order 1)
  exact ⟨t,inferInstance,_,R.system,R.left,rfl,R.aligned,R.linear hp⟩

end PairMap

end
end ANNS.ChapterIV.SmoothCurve
