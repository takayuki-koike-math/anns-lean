module

public import Oka.SplitExtensionArrow

/-! Sectionwise invertibility of a split arrow detects both its coefficient map and its module map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SplitExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections StalkRing Normalize AnalyticChart RegularSequence AnalyticGerm
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {A : Functions X}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {B : Functions Y}
variable {T : Thickening R A} {E : Thickening S B}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Grauert.Map A B f}
variable {M : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable (l : Layers.Lift T E g) (a : N ⟶ push l.σ M)
variable {U V W : Opens Y}

theorem bijective (U : Opens Y) : Function.Bijective (mapPair l a U) ↔
    Function.Bijective (pull l.σ U) ∧ Function.Bijective (action a U) := by
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro b c e
      exact congrArg (proj E N U) (h.injective
        (show mapPair l a U (incl E N U b) = mapPair l a U (incl E N U c) by
          rw [map_incl,map_incl,e]))
    · intro b
      obtain ⟨s,e⟩ := h.surjective (incl T M _ b)
      exact ⟨s.fst,congrArg (proj T M _) e⟩
    · intro s t e
      exact congrArg (fun v : Pair E N U => v.snd) (h.injective
        (show mapPair l a U (nil E N U s) = mapPair l a U (nil E N U t) by
          rw [map_nil,map_nil,e]))
    intro s
    obtain ⟨v,e⟩ := h.surjective (nil T M (pre f U) (upstairs l.σ M U s))
    exact ⟨v.snd,congrArg (fun t : Pair T M (pre f U) => t.snd) e⟩
  rintro ⟨h,k⟩
  constructor
  · intro s t e
    exact Pair.ext (h.injective (congrArg (proj T M _) e))
      (k.injective (congrArg (fun v : Pair T M (pre f U) => v.snd) e))
  intro t
  obtain ⟨b,hb⟩ := h.surjective t.fst
  obtain ⟨c,hc⟩ := k.surjective t.snd
  exact ⟨make E N b c,Pair.ext hb hc⟩

theorem module_iso_iff {P : SheafOfModules.{0} S} (w : N ⟶ P) :
    IsIso w ↔ ∀ U, Function.Bijective (action w U) := by
  constructor
  · intro h U
    refine Function.bijective_iff_has_inverse.mpr ⟨action (inv w) U,?_,?_⟩
    · exact fun s => congrArg (fun k : N ⟶ N => action k U s) (IsIso.hom_inv_id w)
    exact fun s => congrArg (fun k : P ⟶ P => action k U s) (IsIso.inv_hom_id w)
  intro h
  have : Mono w := by
    constructor
    intro L r t e
    ext U s
    exact (h U.unop).injective (congrArg (fun k : L ⟶ P => action k U.unop s) e)
  have : Epi w := by
    apply epi_of_lifts
    intro U s y hy
    exact ⟨U,le_rfl,hy,(h U).surjective _⟩
  exact isIso_of_mono_of_epi w
end Oka.Grauert.SplitExtension
