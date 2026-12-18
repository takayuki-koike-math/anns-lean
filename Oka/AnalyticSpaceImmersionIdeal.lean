module

public import Oka.AnalyticSpaceDescent
public import Oka.AnalyticSpaceImageUniversal

/-! Every closed immersion is defined by a locally finitely generated family of equations, uniquely determined by its morphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

namespace ClosedImmersion
open ProperImage

variable {i : Z ⟶ Y} (k : ClosedImmersion i)

def defining : ClosedIdeal Y := ideal i k.proper

theorem defining_locus : k.defining.locus = Set.range i.base := locus i k.proper

theorem defining_kernel (z : Z) :
    k.defining.ideal (i.base z) = RingHom.ker (i.stalkMap z) := by
  refine le_antisymm (to_kernel i z) fun s hs => (over i k.proper s).mpr ?_
  intro x e
  have h := k.closed.injective e
  subst x
  exact hs

theorem criterion (f : X ⟶ Y) :
    (∃! g : X ⟶ Z, g ≫ i = f) ↔ k.defining.Killed f := by
  let _ := k.mono
  constructor
  · rintro ⟨g,rfl,_⟩
    exact ClosedIdeal.Killed.comp k.defining (f := i) (to_kernel i) g
  intro t
  choose j hj using fun x => k.defining_locus.le (k.defining.lands f t x)
  have c : Continuous j := k.closed.isEmbedding.continuous_iff.mpr
    (show Continuous (i.base ∘ j) from (funext hj : i.base ∘ j = f.base) ▸ f.base.hom.continuous)
  let b : TopCat.of X ⟶ TopCat.of Z := TopCat.ofHom ⟨j,c⟩
  have h (x) : f.base x = i.base (b x) := (hj x).symm
  have l (x : X) {y : Y} (e : f.base x = y) :
      k.defining.ideal y ≤ RingHom.ker (f.atPoint x e) := by
    subst y
    exact t x
  obtain ⟨g,hg⟩ := descent_of_kernel f i b h k.onto (fun x =>
    (k.defining_kernel (b x)).ge.trans (l x (h x)))
  exact ⟨g,hg,fun j e => (cancel_mono i).mp (e.trans hg.symm)⟩

theorem realization : IsIso (core i k.proper) := by
  have w : k.defining.Killed k.defining.inclusion := k.defining.killed
  obtain ⟨g,hg,_⟩ := (k.criterion k.defining.inclusion).mpr w
  let _ := k.mono
  have t : core i k.proper ≫ k.defining.inclusion = i := factorization i k.proper
  refine ⟨g,?_,?_⟩
  · apply (cancel_mono i).mp
    rw [Category.assoc,hg,t,Category.id_comp]
  apply (cancel_mono k.defining.inclusion).mp
  rw [Category.assoc,t,hg,Category.id_comp]

def iso : Z ≅ k.defining.space :=
  have := k.realization
  asIso (core i k.proper)

theorem iso_fac : k.iso.hom ≫ k.defining.inclusion = i := factorization i k.proper

include k in
theorem of_comp {g : W ⟶ Z} (c : ClosedImmersion (g ≫ i)) : ClosedImmersion g := by
  refine ⟨Topology.IsClosedEmbedding.of_comp k.closed.isEmbedding c.closed,fun w r => ?_⟩
  obtain ⟨s,hs⟩ := c.onto w r
  exact ⟨i.stalkMap (g.base w) s,(comp_stalk g i w s).symm.trans hs⟩
end ClosedImmersion
end Oka.Grauert.AnalyticSpace
