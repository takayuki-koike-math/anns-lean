module

public import Oka.AnalyticSpaceOpenSpace
public import Oka.AnalyticSpaceImmersionStable

/-! Recognition and cancellation of open immersions by image and stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

theorem at_bijective {f : X ⟶ Y} {x : X} {y : Y}
    (h : Function.Bijective (f.stalkMap x)) (e : f.base x = y) :
    Function.Bijective (f.atPoint x e) := by
  subst y
  exact h

namespace OpenImmersion

theorem of_iso (e : X ≅ Y) : OpenImmersion e.hom where
  embedding := (isoHomeomorph e).isOpenEmbedding
  stalk x := by
    refine ⟨?_,(ClosedImmersion.of_iso e).onto x⟩
    let p : e.inv.base (e.hom.base x) = x := base_apply e.hom_inv_id x
    have s : Function.Surjective (e.inv.atPoint (e.hom.base x) p) :=
      at_surjective (f := e.inv) ((ClosedImmersion.of_iso e.symm).onto (e.hom.base x)) p
    intro a b h
    obtain ⟨r,rfl⟩ := s a
    obtain ⟨t,rfl⟩ := s b
    exact congrArg (e.inv.atPoint (e.hom.base x) p)
      ((iso_stalk e x r).symm.trans (h.trans (iso_stalk e x t)))

theorem identity (X : AnalyticSpace) : OpenImmersion (𝟙 X) := of_iso (Iso.refl _)

variable {i : Z ⟶ Y} (a : OpenImmersion i)
include a

theorem of_comp {j : X ⟶ Z} (k : OpenImmersion (j ≫ i)) : OpenImmersion j where
  embedding := Topology.IsOpenEmbedding.of_comp j.base a.embedding k.embedding
  stalk x := by
    refine (Function.Bijective.of_comp_iff (j.stalkMap x) (a.stalk (j.base x))).mp ?_
    have h : j.stalkMap x ∘ i.stalkMap (j.base x) = ⇑((j ≫ i).stalkMap x) :=
      funext (fun s => (comp_stalk j i x s).symm)
    rw [h]
    exact k.stalk x

theorem surjective_iso (h : Function.Surjective i.base) : IsIso i := by
  obtain ⟨j,k,_⟩ := a.factor (𝟙 Y) h
  let _ := a.mono
  exact ⟨j,(cancel_mono i).mp (by rw [Category.assoc,k,Category.comp_id,Category.id_comp]),k⟩

theorem descends_open {j : X ⟶ Y} (b : OpenImmersion j) (k : ∀ x, j.base x ∈ Set.range i.base) :
    OpenImmersion (a.descend j k) := by
  apply a.of_comp
  rw [a.descend_comp]
  exact b

end OpenImmersion
end Oka.Grauert.AnalyticSpace
