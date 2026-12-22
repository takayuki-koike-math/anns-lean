module

public import UedaTypeLinearization.Background.FlatSimplyConnectedTriviality

/-! # ANNS IV.8.13. Trivial holonomy of a circle cocycle gives a flat gauge. -/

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


open Ueda.Flat
namespace Monodromy

variable {Z J : Type} [TopologicalSpace Z] (V : J → Set Z)
  (hV : ∀ j, IsOpen (V j)) (hc : ∀ x, ∃ j, x ∈ V j) (t : Flat.Cocycle V)

/-- Lifting criterion applied to the identity map, with the initial point
fixed by the monodromy of every loop. -/
theorem section_of_loops {Y : Type} [TopologicalSpace Y] {f : Y → Z}
    (hf : IsCoveringMap f) [PathConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (x : Z) (e : f ⁻¹' {x})
    (h : ∀ γ : FundamentalGroup Z x,hf.monodromy γ.asHom e = e) :
    ∃ s : C(Z,Y), f ∘ s = id := by
  have hh : f e = ContinuousMap.id Z x := e.property
  obtain ⟨s,hp,_⟩ := hf.existsUnique_continuousMap_lifts_of_range_le hh (by
    intro γ _
    refine ⟨.of ((hf.liftPathQuotient γ.asHom e).cast rfl (congrArg Subtype.val (h γ).symm)),?_⟩
    rw [FundamentalGroup.mapOfEq_apply,
      Path.Homotopic.Quotient.map_cast, IsCoveringMap.map_liftPathQuotient]
    aesop)
  exact ⟨s,hp.2⟩

theorem trivial [PathConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (x : Z) (h : ∀ γ : FundamentalGroup Z x,t.holonomy V hV hc x γ = 1) :
    Flat.classOf V t = 1 := by
  let K := t.coveringCore V hV hc
  let p : K.proj ⁻¹' {x} := ⟨⟨x, (1 : DiscreteCircle)⟩,rfl⟩
  have cov := t.coveringCore_isCoveringMap V hV hc
  have he : ∀ γ : FundamentalGroup Z x,cov.monodromy γ.asHom p = p := by
    intro γ
    have hu : (show DiscreteCircle from (cov.monodromy γ.asHom p).val.snd) = 1 :=
      discreteCircleEquiv.injective ((h γ).trans (map_one discreteCircleEquiv).symm)
    rw [← t.fiber_eta V hV hc (cov.monodromy γ.asHom p)]
    exact congrArg (fun z : DiscreteCircle => (⟨⟨x,z⟩,rfl⟩ : K.proj ⁻¹' {x})) hu
  obtain ⟨s,hs⟩ := section_of_loops cov x p he
  exact (Flat.classOf_eq_one_iff V t).mpr
    ⟨t.sectionGauge V hV hc s hs,t.sectionGauge_coboundary V hV hc s hs⟩

end Monodromy

end
end ANNS.ChapterIV.SmoothCurve
