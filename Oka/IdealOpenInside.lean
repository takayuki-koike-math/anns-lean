module

public import Oka.IdealSteinReduced
public import Oka.FormalLiftsOpen
public import Oka.LocalBaseRestriction

/-! Restriction of a prescribed family of ideals to an open set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect FlatFamily
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {V W : Opens Y} (U : Opens Y) (z : U)
variable {I J : Type}
variable {P Q : Ideals S}

abbrev inside (P : Ideals S) : Ideals (Open.ring U S) :=
  fun y => Ideal.comap (StalkRing.fromOpen S U y) (P y.val)

theorem inside_map (P : Ideals S) :
    Ideal.map (StalkRing.fromOpen S U z) (inside U P z) = P z.val := by
  let e := StalkRing.fromOpen S U z
  ext x
  obtain ⟨a,rfl⟩ := e.surjective x
  rw [Ideal.mem_map_iff_of_surjective e e.surjective]
  exact ⟨by rintro ⟨b,hb,t⟩; exact (e.injective t) ▸ hb,fun h => ⟨a,h,rfl⟩⟩

theorem inside_iff {Q : Ideals (Open.ring U S)} :
    Q = inside U P ↔ ∀ y, Ideal.map (StalkRing.fromOpen S U y) (Q y) = P y.val := by
  refine ⟨fun h => h.symm ▸ fun y => inside_map U y P,fun h => ?_⟩
  funext y
  let e := StalkRing.fromOpen S U y
  ext a
  change a ∈ Q y ↔ e a ∈ P y.val
  rw [← h y,Ideal.mem_map_iff_of_surjective e e.surjective]
  exact ⟨fun ha => ⟨a,ha,rfl⟩,by rintro ⟨b,hb,t⟩; exact (e.injective t) ▸ hb⟩

theorem inside_zero (P : Ideals S) :
    z ∈ zeros (inside U P) ↔ z.val ∈ zeros P := by
  constructor
  · intro h e
    apply h
    unfold inside
    rw [e,Ideal.comap_top]
  · intro h e
    have t := inside_map U z P
    rw [e,Ideal.map_top] at t
    exact h t.symm
end Oka.Grauert.IdealFamily
