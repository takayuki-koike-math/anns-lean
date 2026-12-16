module

public import ANNS.ChapterII.RingedReconstructPatch

/-! # II.3.97. Smoothness of transition functions recovered from the structure sheaf -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


open scoped Manifold ContDiff
open Topology Filter

namespace LocRingSpC
open LocallyRingedSpace.IsOpenImmersion
variable {X Y : LocRingSpC}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


def Represents (W : Opens X.space) (g : X.space → ℂ) : Prop :=
  ∃ s : Sections X.space W, ∀ y : W, X.value y s = g y.val

theorem represents_pull {W : Opens X.space} {g : X.space → ℂ}
    (h : Represents (X := X) W g) (f : Y ⟶ X) :
    Represents (X := Y) ((Opens.map f.val.base).obj W) (g ∘ f.val.base) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨f.val.c.app (op W) s,fun y ↦ (remark_3_95 f (V := W) y s).trans (hs _)⟩

theorem represents_image {W : Opens X.space} {g : Y.space → ℂ}
    (f : X ⟶ Y) [LocallyRingedSpace.IsOpenImmersion f.val]
    (h : Represents (X := X) W (g ∘ f.val.base)) :
    Represents (X := Y) (imageOpen f W) g := by
  obtain ⟨s,hs⟩ := h
  refine ⟨extend f W s,?_⟩
  rintro ⟨_,x,hx,rfl⟩
  exact (value_extend f W s ⟨x,hx⟩).trans (hs _)

theorem represents_smooth {Z : TopCat.{0}} [ChartedSpace E Z]
    {W : Opens Z} {g : Z → ℂ} :
    Represents (X := (Functions.smooth 𝓘(ℝ,E) Z).object) W g ↔
      ∀ x : W, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ g x.val := by
  let P := Functions.smooth 𝓘(ℝ,E) Z
  constructor
  · rintro ⟨s,hs⟩ x
    change P.ring W at s
    obtain ⟨U,hu,i,l,hl⟩ := s.property x
    have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ l x.val := (hl ⟨x.val,hu⟩).1
    apply hc.congr_of_eventuallyEq
    filter_upwards [U.isOpen.mem_nhds hu] with y hy
    exact (hs (i ⟨y,hy⟩)).symm.trans
      ((P.value_point _ s).trans (hl ⟨y,hy⟩).2.symm)
  · intro h
    let t : P.ring W := ⟨fun y ↦ g y.val, TopCat.PrelocalPredicate.sheafifyOf
      (P := P.represents) (U := W) ⟨g,fun y ↦ ⟨h y,rfl⟩⟩⟩
    exact ⟨t,fun y ↦ P.value_point y t⟩

namespace Patch
variable {p q : X.space} (a : Patch X E p) (b : Patch X E q)

theorem test {W : Opens X.space} {g : X.space → ℂ} (h : Represents (X := X) W g)
    {x : E} (hx : x ∈ a.chart.target) (hw : a.chart.symm x ∈ W) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (g ∘ a.chart.symm) x := by
  let y : a.V := ⟨x,show x ∈ (a.V : Set E) from a.target ▸ hx⟩
  have hy : a.i.val.base y ∈ W := (a.symm_chart y) ▸ hw
  rw [← contMDiffAt_subtype_iff (x := y)]
  have hh := (represents_smooth (E := E) (Z := TopCat.of a.V)).mp (represents_pull h a.i) ⟨y,hy⟩
  exact hh.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ congrArg g (a.symm_chart z))

theorem coordinate (l : E →L[ℝ] ℂ) :
    Represents (X := X) (imageOpen a.i ⊤) (l ∘ a.chart) := by
  apply represents_image a.i
  apply (represents_smooth (E := E) (Z := TopCat.of a.V)).mpr
  intro x
  have h := contMDiffAt_subtype_iff (U := a.V) (x := x.val) |>.mpr
    (l.contMDiff.contMDiffAt (n := ∞))
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ congrArg l (a.chart_i z))

theorem transition [FiniteDimensional ℝ E] :
    ContDiffOn ℝ ∞ (a.chart.symm.trans b.chart) (a.chart.symm.trans b.chart).source := by
  intro x hx
  have hb : a.chart.symm x ∈ b.chart.source := hx.2
  rw [b.source] at hb
  obtain ⟨y,hy⟩ := hb
  have hw : a.chart.symm x ∈ imageOpen b.i ⊤ := ⟨y,trivial,hy⟩
  let e := (Module.finBasis ℝ E).equivFunL
  have hl : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Fin (Module.finrank ℝ E) → ℝ) ∞
      (e ∘ (a.chart.symm.trans b.chart)) x := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    let l := Complex.ofRealCLM.comp ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
    exact Complex.reCLM.contMDiff.contMDiffAt.comp x (a.test (b.coordinate l) hx.1 hw)
  have hc := e.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp x hl
  apply ContDiffAt.contDiffWithinAt
  apply contMDiffAt_iff_contDiffAt.mp
  exact hc.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (e.symm_apply_apply _).symm)

end Patch

end LocRingSpC
end ANNS.ChapterII.Ringed
