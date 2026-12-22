module

public import ANNS.ChapterIII.RemmertWindow

/-! # ANNS III.2.184. Compact cuts, properness and saturation for the quotient on points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1410000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.RemmertModel

open Set Filter
open Oka Oka.Grauert Oka.Grauert.AnalyticSpace Oka.Transfer Oka.Stein
open scoped Topology
variable {X Y Z : AnalyticSpace} {I : Type} [Fintype I]
variable {p : X} {U : Opens X} {L : Set X}
variable (H : Forster.HolomorphicallyConvex X)
variable (f : X ⟶ Y) (U : Opens X) (D : Opens Y) {L : Set X}
variable (c : IsCompact L) (e : (U : Set X) = L ∩ f.base ⁻¹' D)

def cutMap (e : (U : Set X) = L ∩ f.base ⁻¹' D) :
    OpenPart.space U ⟶ OpenPart.space D :=
  OpenPart.lift D (OpenPart.inclusion U ≫ f)
    (fun x => (show x.val ∈ L ∩ f.base ⁻¹' D from e ▸ x.property).2)

theorem cut_apply (x : U) : ((cutMap f U D e).base x).val = f.base x.val :=
  base_apply (OpenPart.lift_comp D (OpenPart.inclusion U ≫ f)
    (fun x => (show x.val ∈ L ∩ f.base ⁻¹' D from e ▸ x.property).2)) x

include c in
theorem cut_proper : IsProperMap (cutMap f U D e).base := by
  let _ : LocallyCompactSpace D := D.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨(cutMap f U D e).base.hom.continuous,?_⟩
  intro K k
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have i : (Subtype.val : U → X) '' ((cutMap f U D e).base ⁻¹' K) =
      L ∩ f.base ⁻¹' (Subtype.val '' K) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(show y.val ∈ L ∩ f.base ⁻¹' D from e ▸ y.property).1,_,hy,cut_apply f U D e y⟩
    rintro ⟨hx,t,ht,w⟩
    have hu : x ∈ U := e.ge ⟨hx,show f.base x ∈ D from w ▸ t.property⟩
    let y : U := ⟨x,hu⟩
    refine ⟨y,?_,rfl⟩
    have eq : (cutMap f U D e).base y = t :=
      Subtype.ext ((cut_apply f U D e y).trans w.symm)
    change (cutMap f U D e).base y ∈ K
    exact eq.symm ▸ ht
  rw [i]
  exact c.inter_right ((k.image continuous_subtypeVal).isClosed.preimage f.base.hom.continuous)

abbrev pointMap (X : AnalyticSpace) := Convexity.π X.A

theorem tuple_same (s : I → Coeff X.R ⊤) (x y : X) (t : pointMap X x = pointMap X y) :
    (Coordinates.morphism s).base x = (Coordinates.morphism s).base y :=
  (SteinModel.coordinate_test s x y).mpr (fun i =>
    (Convexity.same X.A x y).mp t (X.T.map ⊤ (s i)))

include H c e in
theorem saturated (l : ∀ x y, pointMap X x = pointMap X y → f.base x = f.base y)
    (x : U) (z : X) (d : pointMap X x.val = pointMap X z) : z ∈ U := by
  let P := Fiber (pointMap X) (pointMap X x.val)
  have a : P ⊆ f.base ⁻¹' D := by
    intro y hy
    change f.base y ∈ D
    rw [l y x.val hy]
    exact (e.le x.property).2
  have b : P ⊆ (U : Set X) ∪ Lᶜ := fun y hy =>
    or_iff_not_imp_right.mpr (fun t => e.ge ⟨not_not.mp t,a hy⟩)
  by_contra k
  have i : z ∈ Lᶜ := fun hz => k (e.ge ⟨hz,a d.symm⟩)
  obtain ⟨y,_,m,n⟩ := (Convexity.connected (reduced_convex H) X.atlas
    (pointMap X x.val)).2 _ _ U.isOpen c.isClosed.isOpen_compl b ⟨x.val,rfl,x.property⟩
      ⟨z,d.symm,i⟩
  exact n (e.le m).1

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.RemmertModel

