module

public import Oka.AnalyticSpaceImmersion
public import Oka.AnalyticSpaceDescent

/-! Open immersions and factorization through an open image by descent on stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

structure OpenImmersion (f : X ⟶ Y) : Prop where
  embedding : Topology.IsOpenEmbedding f.base
  stalk : ∀ x, Function.Bijective (f.stalkMap x)

namespace OpenImmersion
variable {i : Z ⟶ Y} (a : OpenImmersion i)
include a

theorem mono : Mono i :=
  mono_of_injective a.embedding.injective fun z => (a.stalk z).surjective

theorem comp {j : X ⟶ Z} (b : OpenImmersion j) : OpenImmersion (j ≫ i) where
  embedding := a.embedding.comp b.embedding
  stalk x := by
    have h : (j ≫ i).stalkMap x = (j.stalkMap x).comp (i.stalkMap (j.base x)) :=
      RingHom.ext (comp_stalk j i x)
    rw [h]
    exact (b.stalk x).comp (a.stalk _)

theorem factor (f : X ⟶ Y) (k : ∀ x, f.base x ∈ Set.range i.base) :
    ∃! g : X ⟶ Z, g ≫ i = f := by
  choose r hr using k
  have e : i.base ∘ r = f.base := funext hr
  have c : Continuous r :=
    a.embedding.isEmbedding.continuous_iff.mpr (e.symm ▸ f.base.hom.continuous)
  let j : TopCat.of X ⟶ TopCat.of Z := TopCat.ofHom ⟨r,c⟩
  have h (x : X) : f.base x = i.base (j x) := (hr x).symm
  obtain ⟨l,hl⟩ := descent_of_kernel f i j h (fun z => (a.stalk z).2) (by
    intro x s hs
    have t : s = 0 := (a.stalk _).1 ((show i.stalkMap _ s = 0 from hs).trans (map_zero _).symm)
    rw [t]
    exact Ideal.zero_mem _)
  let _ := a.mono
  exact ⟨l,hl,fun g hg => (cancel_mono i).mp (hg.trans hl.symm)⟩

def descend (a : OpenImmersion i) (f : X ⟶ Y) (k : ∀ x, f.base x ∈ Set.range i.base) :=
  (a.factor f k).exists.choose

theorem descend_comp (f : X ⟶ Y) (k : ∀ x, f.base x ∈ Set.range i.base) :
    a.descend f k ≫ i = f := (a.factor f k).exists.choose_spec
end OpenImmersion
end Oka.Grauert.AnalyticSpace
