module

public import Oka.AnalyticPullbackClosedKernel

/-! The map on closed fibres is an isomorphism of the full local rings, retaining infinitesimal structure. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f) (v : Grauert.Map C B r)
variable (a : Atlas A) (c : Atlas C)
variable [T2Space Y] (b : Atlas B)
variable (p : space u v a c) {D : Type} [CommRing D]

abbrev closedMap :
    baseStalk A p.val.1 ⧸ oldIdeal u v a c p →+* ringAt u v a c p ⧸ newIdeal u v a c b p :=
  Ideal.quotientMap _ (fromFirst u v a c b p) (maps_old u v a c b p)

theorem closed_bijective : Function.Bijective (closedMap u v a c b p) := by
  constructor
  · intro s t h
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [closedMap,Ideal.quotientMap_mk,Ideal.quotientMap_mk,Ideal.Quotient.eq,← map_sub] at h
    apply Ideal.Quotient.eq.mpr
    exact (closed_comap u v a c b p).le h
  intro t
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective t
  obtain ⟨x,h⟩ := closed_onto u v a c b p y
  exact ⟨Ideal.Quotient.mk _ x,Ideal.Quotient.eq.mpr h⟩

def closedEquiv :
    baseStalk A p.val.1 ⧸ oldIdeal u v a c p ≃+* ringAt u v a c p ⧸ newIdeal u v a c b p :=
  RingEquiv.ofBijective _ (closed_bijective u v a c b p)

theorem closedEquiv_mk (s : baseStalk A p.val.1) :
    closedEquiv u v a c b p (Ideal.Quotient.mk _ s) =
      Ideal.Quotient.mk _ (fromFirst u v a c b p s) := rfl
end Oka.Grauert.AnalyticPullback
