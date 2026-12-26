module

public import ANNSUedaBridge.PointedModelBijection

/-! # ANNS IV.1.13. Identity and composition agree with the usual operations on function germs -/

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

theorem acts_value {T : LocRingSpC} (r : PointRep x y) (a : T ⟶ A.X)
    (h : Inside a r.dom) (p : T.space) :
    (r.acts a h).val.base p = extendMap r (a.val.base p) :=
  (r.acts_base a h p).trans (extend_inside r _ (h p)).symm

theorem extend_comp (r : PointRep x y) (s : PointRep y z) :
    extendMap (r.comp s) =ᶠ[𝓝 x] extendMap s ∘ extendMap r := by
  let W := (r.comp s).dom
  have c : x ∈ W := (r.comp s).covers (mem_point x)
  filter_upwards [W.isOpen.eventually_mem c] with p hp
  let a := A.X.inclusion W
  have h : Inside a (r.comp s).dom := inside_inclusion le_rfl
  have k := h.smaller (r.before_le s.dom)
  have d := ((r.comp s).acts_inclusion).symm.trans (r.acts_comp s a h)
  let q : W := ⟨p,hp⟩
  refine (extend_inside (r.comp s) p hp).trans ?_
  exact (congrArg (fun u : A.X.restrict W ⟶ C.X => u.val.base q) d).trans
    ((acts_value s (r.acts a k) (r.acts_inside (V:=s.dom) h) q).trans
      (congrArg (extendMap s) (acts_value r a k q)))

theorem example_1_13_comp (f : A.atPoint x ⟶ B.atPoint y) (g : B.atPoint y ⟶ C.atPoint z) :
    (example_1_13 x z (f ≫ g)).val =
      (example_1_13 y z g).val.compTendsto' (example_1_13 x y f).val
        (mapGerm_tendsto (example_1_13 x y f)) := by
  obtain ⟨r,rfl⟩ := representative f
  obtain ⟨s,rfl⟩ := representative g
  exact Filter.Germ.coe_eq.mpr (extend_comp r s)

theorem example_1_13_id (x : A.X.space) :
    (example_1_13 x x (𝟙 (A.atPoint x))).val = (id : A.X.space → A.X.space) := by
  change (extendMap (Rep.identity (A.atPoint x)) : Filter.Germ (𝓝 x) A.X.space) = _
  rw [Filter.Germ.coe_eq]
  exact Eventually.of_forall fun p => extend_inside (Rep.identity (A.atPoint x)) p trivial

end RedCpxSp
end
end ANNS.ChapterIV