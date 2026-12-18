module

public import Oka.AnalyticSpaceCoordinatesProduct
public import Oka.AnalyticSpaceOpenGlue

/-! A chart for a product represents all pairs whose underlying points land in an open set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian


variable {W X Y Z : AnalyticSpace}

structure ProductPatch (X Z : AnalyticSpace) where
  source : AnalyticSpace
  fst : source ⟶ X
  snd : source ⟶ Z
  embedding : Topology.IsOpenEmbedding (fun p : source => (fst.base p,snd.base p))
  exists_lift : ∀ {T : AnalyticSpace} (f : T ⟶ X) (g : T ⟶ Z),
    (∀ t, (f.base t,g.base t) ∈ Set.range (fun p : source => (fst.base p,snd.base p))) →
    ∃ h : T ⟶ source, h ≫ fst = f ∧ h ≫ snd = g
  hom_ext : ∀ {T : AnalyticSpace} {f g : T ⟶ source},
    f ≫ fst = g ≫ fst → f ≫ snd = g ≫ snd → f = g

namespace ProductPatch

def base (C : ProductPatch X Z) : TopCat.of C.source ⟶ TopCat.of (X × Z) :=
  TopCat.ofHom ⟨fun p => (C.fst.base p,C.snd.base p),C.embedding.continuous⟩

def domain (C : ProductPatch X Z) : Opens (X × Z) :=
  ⟨Set.range C.base,C.embedding.isOpen_range⟩

theorem mem (C : ProductPatch X Z) (x : C.source) : C.base x ∈ C.domain :=
  Set.mem_range_self _

variable {U : Opens X} {V : Opens Z}
variable {j : W ⟶ OpenPart.space U} {g : W ⟶ OpenPart.space V}

def rectangle (h : IsProduct j g) : ProductPatch X Z where
  source := W
  fst := j ≫ OpenPart.inclusion U
  snd := g ≫ OpenPart.inclusion V
  embedding := ((OpenPart.immersion U).embedding.prodMap
    (OpenPart.immersion V).embedding).comp (IsProduct.embedding h)
  exists_lift f k e := by
    have p (t) : f.base t ∈ U := by
      obtain ⟨w,hw⟩ := e t
      rw [← show (j.base w).val = f.base t from congrArg Prod.fst hw]
      exact (j.base w).property
    have q (t) : k.base t ∈ V := by
      obtain ⟨w,hw⟩ := e t
      rw [← show (g.base w).val = k.base t from congrArg Prod.snd hw]
      exact (g.base w).property
    refine ⟨IsProduct.pair h (OpenPart.lift U f p) (OpenPart.lift V k q),?_,?_⟩
    · rw [← Category.assoc,IsProduct.pair_left,OpenPart.lift_comp]
    rw [← Category.assoc,IsProduct.pair_right,OpenPart.lift_comp]
  hom_ext a b := by
    have := (OpenPart.immersion U).mono
    have := (OpenPart.immersion V).mono
    exact h.hom_ext ((cancel_mono (OpenPart.inclusion U)).mp (by simpa only [Category.assoc] using a))
      ((cancel_mono (OpenPart.inclusion V)).mp (by simpa only [Category.assoc] using b))

theorem cover (p : X × Z) : ∃ C : ProductPatch X Z, p ∈ C.domain := by
  obtain ⟨U,V,h,k,W,j,g,t⟩ := Coordinates.local_products p.1 p.2
  obtain ⟨w,e,d⟩ := IsProduct.product_points t ⟨p.1,h⟩ ⟨p.2,k⟩
  exact ⟨rectangle t,w,Prod.ext (congrArg Subtype.val e) (congrArg Subtype.val d)⟩

def chart (p : X × Z) := (cover p).choose
theorem chart_mem (p : X × Z) : p ∈ (chart p).domain := (cover p).choose_spec
end ProductPatch
end Oka.Grauert.AnalyticSpace
