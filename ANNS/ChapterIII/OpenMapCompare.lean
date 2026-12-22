module

public import ANNS.ChapterIII.OpenMapFamily

/-! # ANNS III.2.71–72. Comparing pullbacks of sections on overlaps -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L B C : LocRingSpC} {α : Type}
open Modification IdentityGluing Cartier Cartier.Pullback
open QuotientCoherence (germAt germAt_res)
attribute [local instance] OpenLift.incl_open
variable {U : Opens R.space} {V : Opens T.space} {x : T.space}

attribute [local instance] Family.immersion
variable (D : Family T R α)

abbrev Family.pre (U : Opens R.space) := (Opens.map D.base).obj U

theorem Family.pre_iff (j : α) (p : (D.piece j).space) :
    (D.i j).val.base p ∈ D.pre U ↔ (D.v j).val.base p ∈ U := by
  change D.fn _ ∈ U ↔ _
  rw [D.fn_on]

def Family.Matches (s : Sections R.space U) (t : Sections T.space V) : Prop :=
  ∀ j (p : (D.piece j).space) (ht : (D.i j).val.base p ∈ V)
    (hs : (D.v j).val.base p ∈ U), read (D.i j) t p ht = read (D.v j) s p hs

theorem Family.transfer (s : Sections R.space U) (t : Sections T.space V) (j : α)
    (hv : (V : Set T.space) ⊆ range (D.i j).val.base)
    (he : ∀ (p : (D.piece j).space) (ht : (D.i j).val.base p ∈ V)
      (hs : (D.v j).val.base p ∈ U), read (D.i j) t p ht = read (D.v j) s p hs) :
    D.Matches s t := by
  intro k y ht hs
  obtain ⟨x,hx⟩ := hv ht
  obtain ⟨C,a,b,p,ha,hb,e,rfl,rfl⟩ := overlap_point _ _ hx
  have hx' : (D.i j).val.base (a.val.base p) ∈ V := hx.symm ▸ ht
  have hy' : (D.v j).val.base (a.val.base p) ∈ U := (D.same j k _ _ hx).symm ▸ hs
  have k₁ := read_congr e t p hx' ht
  have k₂ := read_congr (D.agree j k a b ha hb e) s p hy' hs
  rw [read_comp,read_comp,he _ hx' hy'] at k₁
  rw [read_comp,read_comp] at k₂
  exact (openStalk b p).injective (k₁.symm.trans k₂)

abbrev Family.window (U : Opens R.space) (j : α) :=
  imageOpen (D.i j) ((Opens.map (D.v j).val.base).obj U)

def Family.localSection (s : Sections R.space U) (j : α) :
    Sections T.space (D.window U j) :=
  LocRingSpC.extend (D.i j) _ ((D.v j).val.c.app (op U) s)

theorem Family.local_match (s : Sections R.space U) (j : α) :
    D.Matches s (D.localSection s j) := by
  apply D.transfer s _ j (image_subset_range _ _)
  intro p ht hs
  exact (extend_germ (D.i j) ((D.v j).val.c.app (op U) s) hs).trans
    (read_app (D.v j) s p hs).symm

theorem Family.match_germ {P : Opens T.space} {s : Sections R.space U}
    {t : Sections T.space V} {w : Sections T.space P}
    (ht : D.Matches s t) (hw : D.Matches s w)
    (hx : x ∈ D.pre U) (hv : x ∈ V) (hp : x ∈ P) :
    germAt T hv t = germAt T hp w := by
  obtain ⟨j,p,rfl⟩ := D.cover x
  have h := (D.pre_iff _ _).mp hx
  exact (openStalk (D.i j) p).injective ((ht j p hv h).trans (hw j p hp h).symm)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent
