module

public import ANNS.ChapterIII.PicardUnitaryRange
public import ANNS.ChapterII.FlatExtensionFunctor
public import ANNS.ChapterII.FlatExtensionLines

/-! # ANNS IV.6.4–5. Existence and uniqueness of a representative of the unitary extension germ. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.AlgebraicTopology ANNS.LineClass ANNS.CousinData ANNS.CousinData.Flat
open Potentials FlatLines OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterII.Transition FlatClass FlatClass.Extension
open scoped Classical
namespace ComparisonLine
attribute [local instance] has_ext
variable {R T : LocRingSpC} {X : TopCat.{0}} {Z : Set X}

set_option maxHeartbeats 320000
abbrev Phase (X : TopCat.{0}) := Group₁ X Circle
abbrev Over (Z : Set X) := Phase (TopCat.of Z)

def restrict {Z D : Set X} (h : Z ⊆ D) (a : Over D) : Over Z :=
  action (X:=TopCat.of D) (Y:=TopCat.of Z) Circle (along (X:=X) h) a

theorem restrict_trans {Z D E : Set X} (h : Z ⊆ D) (k : D ⊆ E) (a : Over E) :
    restrict h (restrict k a) = restrict (h.trans k) a :=
  action_comp (X:=TopCat.of E) (Y:=TopCat.of D) (T:=TopCat.of Z) (G := Circle)
    (along (X:=X) k) (along (X:=X) h) a

theorem restrict_refl (a : Over Z) : restrict (Subset.refl Z) a = a := action_id a

theorem restrict_cech {ι : Type} {D : Opens X} (h : Z ⊆ D)
    (c : Cocycle ι (TopCat.of D) Circle) (hc : c.IsFlat) :
    restrict h (cech c hc) = restrictClass c hc h :=
  action_cech (X:=TopCat.of D) (Y:=TopCat.of Z) c hc (along (X:=X) h)

variable [T3Space X]
theorem extension (k : IsCompact Z) (a : Over Z) :
    ∃ (V : Opens X) (h : Z ⊆ V) (b : Over (V : Set X)),restrict h b = a := by
  obtain ⟨ι,c,hc,rfl⟩ := cech_surjective a
  obtain ⟨V,h,κ,_,e,he,z⟩ := extend_class k c hc
  exact ⟨V,h,cech e he,(restrict_cech h e he).trans z⟩

theorem agree (k : IsCompact Z) {V W : Opens X} (h : Z ⊆ V) (j : Z ⊆ W)
    (b : Over (V : Set X)) (c : Over (W : Set X)) (u : restrict h b = restrict j c) :
    ∃ (S : Opens X) (_ : Z ⊆ S) (i : S ≤ V) (l : S ≤ W),restrict i b = restrict l c := by
  obtain ⟨ι,d,hd,rfl⟩ := cech_surjective b
  obtain ⟨κ,e,he,rfl⟩ := cech_surjective c
  rw [restrict_cech h d hd,restrict_cech j e he] at u
  obtain ⟨S,s,i,l,v⟩ := agree_class k hd he h j u
  exact ⟨S,s,i,l,(restrict_cech i d hd).trans (v.trans (restrict_cech l e he).symm)⟩

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
