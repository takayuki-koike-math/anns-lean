module

public import ANNSUedaBridge.PointedModelIdeal
public import ANNS.ChapterIII.QuotientModelUnique
public import ANNS.ChapterIII.IdentityCharts
public import ANNS.ChapterIII.ReducedFunctionSheaf
public import Mathlib.Order.Filter.Germ.Basic

/-! # ANNS IV.1.13. Actual function germs of pointed holomorphic maps -/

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

/-- A pointwise description on actual functions, independent of any model
or ideal. Holomorphicity near x means that locally the function is the
underlying map of a holomorphic morphism of complex spaces. -/
def HolomorphicNear (x : A.X.space) (f : A.X.space → B.X.space) : Prop :=
  ∃ (U : Opens A.X.space), x ∈ U ∧ ∃ g : A.X.restrict U ⟶ B.X,
    ∀ p : U, g.val.base p = f p.val

/-- Ordinary function germs at x, with a representative holomorphic at x
and sending x to y. -/
abbrev MapGerm (x : A.X.space) (y : B.X.space) :=
  {g : Filter.Germ (𝓝 x) B.X.space // ∃ f : A.X.space → B.X.space,
    (f : Filter.Germ (𝓝 x) B.X.space) = g ∧ f x = y ∧ HolomorphicNear (B:=B) x f}

abbrev PointRep (x : A.X.space) (y : B.X.space) :=
  ANM.Rep (A.atPoint x) (B.atPoint y)

def extendMap (r : PointRep x y) (p : A.X.space) : B.X.space :=
  if h : p ∈ r.dom then r.map.val.base ⟨p,h⟩ else y

theorem extend_inside (r : PointRep x y) (p : A.X.space) (hp : p ∈ r.dom) :
    extendMap r p = r.map.val.base ⟨p,hp⟩ :=
  dite_eq_left hp

theorem extend_at (r : PointRep x y) : extendMap r x = y := by
  have h := r.covers (mem_point x)
  rw [extend_inside r x h]
  exact (respects_iff h r.map).mp r.respects

def toMapGerm (r : PointRep x y) : MapGerm x y :=
  ⟨(extendMap r : Filter.Germ (𝓝 x) B.X.space),extendMap r,rfl,extend_at r,
    r.dom,r.covers (mem_point x),r.map,fun p => (extend_inside r p.val p.property).symm⟩

theorem restricted_value (r : PointRep x y) {U : Opens A.X.space} (h : U ≤ r.dom)
    (p : U) : (inclusionLE (R:=A.X) h ≫ r.map).val.base p = extendMap r p.val := by
  rw [extend_inside r p.val (h p.property)]
  exact congrArg r.map.val.base
    (Subtype.ext (into_base (A.X.inclusion U) (inside_inclusion h) p))

theorem ext_on_open {T : LocRingSpC} {U : Opens A.X.space} {f g : A.X.restrict U ⟶ T}
    (h : ∀ p, f.val.base p = g.val.base p) : f = g :=
  SteinCover.QuotientModel.ext_of_reduced
    (IdentityGluing.space_out (A.X.inclusion U) A.complex)
    (ReducedFunctions.reduced_open (A.X.inclusion U) A.reduced) h

end RedCpxSp
end
end ANNS.ChapterIV