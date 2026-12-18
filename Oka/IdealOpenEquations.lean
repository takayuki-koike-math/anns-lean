module

public import Oka.IdealOpenInside

/-! After restriction a local system of equations becomes a global ideal. Extension to the source commutes with this operation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect FlatFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {l m : List (Coeff S ⊤)} {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} (U : Opens Y) (z : U)
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}

theorem Defines.inside_global {s : I → Coeff S U} (h : Defines P s) :
    Global (inside U P) := by
  let v : I → Coeff (Open.ring U S) ⊤ := fun i => ρ S (Open.up_le U) (s i)
  refine ⟨Nullstellensatz.ideal v,(inside_iff U).mpr ?_⟩
  intro y
  rw [AnalyticSets.ext,Nullstellensatz.germ_ideal,Nullstellensatz.idealAt,
    Nullstellensatz.generated,Ideal.map_span,← range_comp,h y.val y.property,
    Nullstellensatz.generated]
  exact congrArg (fun w => Ideal.span (range w))
    (funext fun i => StalkRing.fromOpen_global S U y (s i))

theorem Local.near (h : Local P) (p : Y) :
    ∃ W : Opens Y, p ∈ W ∧ ∀ V : Opens Y, V ≤ W → Global (inside V P) := by
  obtain ⟨W,hp,I,fI,s,k⟩ := h p
  exact ⟨W,hp,fun V i => (k.restrict i).inside_global V⟩

theorem inside_pulled :
    pulled (openLift u U) (inside U P) = inside (pre f U) (pulled u P) := by
  apply (inside_iff (pre f U)).mpr
  intro x
  let e := StalkRing.fromOpen S U (Locality.part f U x)
  let v := StalkRing.fromOpen R (pre f U) x
  let h := pullAt (openLift u U) x
  let j := pullAt u x.val
  change Ideal.map v (Ideal.map h (inside U P (Locality.part f U x))) = Ideal.map j (P (f x.val))
  have a : v.toRingHom.comp h = j.comp e.toRingHom :=
    RingHom.ext fun z => LocalBase.pull_restrict u U x z
  have b : Ideal.map e.toRingHom (inside U P (Locality.part f U x)) = P (f x.val) :=
    inside_map U (Locality.part f U x) P
  change Ideal.map v.toRingHom _ = _
  rw [Ideal.map_map,a,← Ideal.map_map,b]
end Oka.Grauert.IdealFamily
