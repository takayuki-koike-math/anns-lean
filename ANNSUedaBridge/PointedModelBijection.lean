module

public import ANNSUedaBridge.PointedModelEquality

/-! # ANNS IV.1.13. Pointed holomorphic germs and the hom-set of models -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

namespace RedCpxSp

open ANM
variable {A B C : RedCpxSp} {x : A.X.space} {y : B.X.space} {z : C.X.space}

def pointedRep {U : Opens A.X.space} (h : x ∈ U) (u : A.X.restrict U ⟶ B.X)
    (w : u.val.base ⟨x,h⟩ = y) : PointRep x y where
  dom := U
  covers := point_covers.mpr h
  map := u
  respects := (respects_iff h u).mpr w

theorem germOf_surjective (x : A.X.space) (y : B.X.space) :
    Surjective (germOf (x:=x) (y:=y)) := by
  rintro ⟨g,f,rfl,w,U,h,u,e⟩
  let r : PointRep x y := pointedRep h u ((e ⟨x,h⟩).trans w)
  refine ⟨r.arrow,Subtype.ext ?_⟩
  change (extendMap r : Filter.Germ (𝓝 x) B.X.space) = (f : Filter.Germ (𝓝 x) B.X.space)
  rw [Filter.Germ.coe_eq]
  filter_upwards [U.isOpen.eventually_mem h] with p hp
  exact (extend_inside r p hp).trans (e ⟨p,hp⟩)

/-- Example IV.1.13. The right hand side uses ordinary function germs. -/
def example_1_13 (x : A.X.space) (y : B.X.space) :
    (A.atPoint x ⟶ B.atPoint y) ≃ MapGerm x y :=
  Equiv.ofBijective _ ⟨germOf_injective x y,germOf_surjective x y⟩

theorem example_1_13_apply (r : PointRep x y) :
    (example_1_13 x y r.arrow).val =
      (extendMap r : Filter.Germ (𝓝 x) B.X.space) := rfl

theorem mapGerm_tendsto (g : MapGerm x y) : g.val.Tendsto (𝓝 y) := by
  obtain ⟨a,e⟩ := germOf_surjective x y g
  obtain ⟨r,rfl⟩ := representative a
  rw [← e]
  change (extendMap r : Filter.Germ (𝓝 x) B.X.space).Tendsto _
  rw [Filter.Germ.coe_tendsto]
  conv_rhs => rw [← extend_at r]
  change ContinuousAt (extendMap r) x
  apply ContinuousOn.continuousAt _ (r.dom.isOpen.mem_nhds (r.covers (mem_point x)))
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (r.dom : Set A.X.space).domRestrict (extendMap r) = r.map.val.base :=
    funext (fun p => extend_inside r p.val p.property)
  rw [h]
  exact r.map.val.base.hom.continuous

end RedCpxSp
end
end ANNS.ChapterIV