module

public import Oka.ClosedChangeSheaf
public import Oka.FormalLiftsGerms

/-! Criterion for a sheaf map to be an isomorphism, expressed on the complex vector spaces of germs. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect FlatFamily
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {B : Functions Y} {D : Thickening S B} {U V W : Opens Y}
variable {L N : SheafOfModules.{0} S} (c : ℂ →+* Coeff S ⊤)

theorem mono_iff (e : L ⟶ N) :
    Mono e ↔ ∀ p, Function.Injective (morph c p e) := by
  refine ⟨fun _ => ComplexStalk.injective c e,fun t => ?_⟩
  have i (U : Opens Y) : Function.Injective (action e U) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply FormalLifts.vanishes c
    intro p hp
    apply t p
    rw [morph_germ,hx,ComplexStalk.at_zero,map_zero]
  constructor
  intro K v w eq
  ext U x
  apply i
  exact congrArg (fun t : K ⟶ N => action t U.unop x) eq

theorem iso_iff (e : L ⟶ N) :
    IsIso e ↔ ∀ p, Function.Bijective (morph c p e) := by
  refine ⟨fun _ p => ⟨ComplexStalk.injective c e p,ComplexStalk.onto c p e⟩,fun h => ?_⟩
  have := (mono_iff c e).mpr fun p => (h p).1
  have := (FormalLifts.stalk_epi c e).mpr fun p => (h p).2
  exact isIso_of_mono_of_epi _
end Oka.Grauert.ClosedChange

