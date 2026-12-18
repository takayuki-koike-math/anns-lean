module

public import Oka.AnalyticSpacePureFinite

/-! Universal epimorphy is equivalent to a monic adjunction unit for all coherent modules. No properness is needed, even in the converse. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {M : SheafOfModules.{0} Y.R} {N : SheafOfModules.{0} X.R}
variable {U V : Opens Y}
variable {f : X ⟶ Y} (a : UniversallyEpic f)

theorem onto_of_closed (c : IsClosedMap f.base) [Mono (UnitMap.arrow f)] :
    Function.Surjective f.base := by
  intro y
  by_contra n
  obtain ⟨U,hy,u⟩ := Evaluated.shrink (z := y) (U := ⊥) c (fun x => (n ⟨x.val,x.property⟩).elim)
  have a : (1 : Coeff Y.R U) = 0 := UnitMap.sections_of_mono f U
    (GermFamily.germ_ext fun x => (show False from u x.property).elim)
  have k := congrArg (Y.evaluations.ev ⟨y,hy⟩) a
  rw [map_one,map_zero] at k
  exact one_ne_zero k

theorem epic_of_closed (c : IsClosedMap f.base) [Mono (UnitMap.arrow f)] : Epi f :=
  AnalyticSpace.epi_of_injective f (onto_of_closed c) (UnitMap.sections_of_mono f)

theorem proper_from_singleton (k : Z ⟶ Y) [Subsingleton Z] : IsProperMap k.base :=
  isProperMap_iff_isCompact_preimage.mpr ⟨k.base.hom.continuous,fun K _ =>
    (Set.toFinite (k.base ⁻¹' K)).isCompact⟩

theorem PureOnCoherent.universal (l : PureOnCoherent f) : UniversallyEpic f := by
  apply (universal_iff f).mpr
  intro D d i
  have h := proper_from_singleton i
  have e := UnitMap.finite_of_injective i h (fun _ _ _ => Subsingleton.elim _ _)
  have b := (finite_unit_mono (FibreProduct.canonical f i) h e).mp (l (ProperImage.coherent i h))
  exact epic_of_closed (f := pullback.snd f i) (fun K _ => (Set.toFinite _).isClosed)

theorem pure_iff_universal : PureOnCoherent f ↔ UniversallyEpic f :=
  ⟨PureOnCoherent.universal,UniversallyEpic.pure⟩

theorem UniversallyEpic.onto (a : UniversallyEpic f) : Function.Surjective f.base := by
  intro y
  let t := FibreProduct.canonical f (pointIn y)
  have : Mono (UnitMap.arrow (pullback.snd f (pointIn y))) := (a.stable t).mono
  obtain ⟨w,e⟩ := onto_of_closed (f := pullback.snd f (pointIn y))
    (fun _ _ => (Set.toFinite _).isClosed) star
  exact ⟨(pullback.fst f (pointIn y)).base w,(base_apply t.w w).trans (congrArg (pointIn y).base e)⟩

theorem PureOnCoherent.stable (l : PureOnCoherent f) {j : W ⟶ X} {g : W ⟶ Z} {k : Z ⟶ Y}
    (sq : IsPullback j g f k) : PureOnCoherent g :=
  (l.universal.stable sq).pure
end BaseChange
end Oka.Grauert.AnalyticSpace
