module

public import Oka.FibreExceptional

/-! The space of fibre components with the quotient topology. The two maps and their point-set fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]


/-- A point records a base point and one connected component of its fibre. -/
def Middle (f : TopCat.of X ⟶ TopCat.of Y) := Σ y : Y, components univ f y

def point (f : TopCat.of X ⟶ TopCat.of Y) (x : X) : Middle f :=
  ⟨f x,ConnectedComponents.mk (⟨x,trivial,rfl⟩ : points univ f (f x))⟩

instance topology (f : TopCat.of X ⟶ TopCat.of Y) : TopologicalSpace (Middle f) :=
  TopologicalSpace.coinduced (point f) inferInstance

def out (z : Middle f) : Y := z.1

def sheet (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) (c : components univ f p) : Middle f :=
  ⟨p,c⟩

theorem sheet_injective (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) :
    Function.Injective (sheet f p) :=
  fun _ _ e => eq_of_heq (Sigma.mk.inj e).2

theorem sheet_mk (x : points univ f p) :
    sheet f p (ConnectedComponents.mk x) = point f x.val := by
  obtain ⟨x,_,hx⟩ := x
  change f x = p at hx
  subst p
  rfl

def select (z : Middle f) : X := (rep z.2).val

theorem point_select (z : Middle f) : point f (select z) = z := by
  change point f (rep z.2).val = _
  rw [← sheet_mk,mk_rep]
  rfl

theorem quotient (f : TopCat.of X ⟶ TopCat.of Y) : Topology.IsQuotientMap (point f) :=
  ⟨⟨rfl⟩,fun z => ⟨select z,point_select z⟩⟩

def π (f : TopCat.of X ⟶ TopCat.of Y) : TopCat.of X ⟶ TopCat.of (Middle f) :=
  TopCat.ofHom ⟨point f,(quotient f).continuous⟩

def δ (f : TopCat.of X ⟶ TopCat.of Y) : TopCat.of (Middle f) ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨out,(quotient f).continuous_iff.mpr f.hom.continuous⟩

theorem factor (f : TopCat.of X ⟶ TopCat.of Y) : π f ≫ δ f = f := rfl

theorem fibre_out (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) :
    Fiber (δ f) p = Set.range (sheet f p) := by
  ext z
  refine ⟨?_,by rintro ⟨c,rfl⟩; exact rfl⟩
  rintro (e : z.1 = p)
  subst p
  exact ⟨z.2,rfl⟩

theorem fibre_point (z : Middle f) : Fiber (π f) z =
    Subtype.val '' connectedComponent (rep z.2) := by
  ext x
  constructor
  · intro h
    have hx : f x = z.1 := congrArg out h
    let y : points univ f z.1 := ⟨x,trivial,hx⟩
    refine ⟨y,ConnectedComponents.coe_eq_coe'.mp (sheet_injective f z.1 ?_),rfl⟩
    rw [sheet_mk,mk_rep]
    exact h
  · rintro ⟨y,hy,rfl⟩
    change point f y.val = _
    rw [← sheet_mk,ConnectedComponents.coe_eq_coe'.mpr hy,mk_rep]
    rfl

theorem connected (z : Middle f) : IsConnected (Fiber (π f) z) := by
  rw [fibre_point]
  exact isConnected_connectedComponent.image _ continuous_subtypeVal.continuousOn
end Oka.Grauert.SteinFactor
