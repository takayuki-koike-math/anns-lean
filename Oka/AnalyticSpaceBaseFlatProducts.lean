module

public import Oka.AnalyticSpaceBaseFlatDescent

/-! Open immersions and products have flat projections, also in the presence of nilpotents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange TraceTensor


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}

theorem open_flat (h : OpenImmersion f) (x : X) : FlatAt f x :=
  RingHom.Flat.of_bijective (h.stalk x)

theorem point_flat (f : X ⟶ pt) (x : X) : FlatAt f x := by
  have b : Function.Bijective (pt.scalarAt (f.base x)) :=
    ⟨Function.LeftInverse.injective (g := pt.residue (f.base x)) (pt.residue_scalar _),pt_scalar _⟩
  exact (RingHom.Flat.comp_iff_of_bijective_right (f := f.stalkMap x) b).mp
    (RingHom.Flat.of_isField (Field.toIsField ℂ) _)

theorem product_left (h : IsProduct j g) (w : W) : FlatAt j w :=
  stable_left h w (point_flat _ _)

theorem product_right (h : IsProduct j g) (w : W) : FlatAt g w :=
  stable h w (point_flat _ _)

theorem first (X Z : AnalyticSpace) (w : X × Z) : FlatAt (ProductPatch.left X Z) w :=
  product_left (ProductPatch.product X Z) w

theorem second (X Z : AnalyticSpace) (w : X × Z) : FlatAt (ProductPatch.right X Z) w :=
  product_right (ProductPatch.product X Z) w

theorem flat_iff_bijective (h : ClosedImmersion f) (x : X) :
    FlatAt f x ↔ Function.Bijective (f.stalkMap x) :=
  ⟨fun l => ⟨l.injective,h.onto x⟩,RingHom.Flat.of_bijective⟩
end BaseChange
end Oka.Grauert.AnalyticSpace
