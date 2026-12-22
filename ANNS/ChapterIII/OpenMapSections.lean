module

public import ANNS.ChapterIII.OpenMapCompare

/-! # ANNS III.2.71–72. Descent of pullbacks via the structure sheaf -/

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

theorem Family.window_le (U : Opens R.space) (j : α) : D.window U j ≤ D.pre U := by
  rintro _ ⟨p,ht,rfl⟩
  exact (D.pre_iff _ _).mpr ht

theorem Family.pull_exists (s : Sections R.space U) :
    ∃! t : Sections T.space (D.pre U), D.Matches s t := by
  have hc : D.pre U ≤ ⨆ j, D.window U j := by
    intro x hx
    obtain ⟨j,p,rfl⟩ := D.cover x
    exact Opens.mem_iSup.mpr ⟨j,p,(D.pre_iff j p).mp hx,rfl⟩
  have he : TopCat.Presheaf.IsCompatible T.space.presheaf (D.window U) (D.localSection s) := by
    intro j k
    apply TopCat.Presheaf.section_ext T.space.sheaf
    intro x hx
    refine (germAt_res (R := T) inf_le_left hx (D.localSection s j)).trans
      (Eq.trans ?_ (germAt_res (R := T) inf_le_right hx (D.localSection s k)).symm)
    exact D.match_germ (D.local_match s j) (D.local_match s k)
      (D.window_le U j hx.1) hx.1 hx.2
  obtain ⟨t,ht,_⟩ := T.space.sheaf.existsUnique_gluing' (D.window U) (D.pre U)
    (fun j => homOfLE (D.window_le U j)) hc (D.localSection s) he
  have hm : D.Matches s t := by
    intro j p hp hz
    have hq : (D.i j).val.base p ∈ D.window U j := ⟨p,hz,rfl⟩
    have hg := congrArg (germAt T hq) (ht j)
    have hr := (germAt_res (R := T) (D.window_le U j) hq t).symm.trans hg
    exact (congrArg (sharp (D.i j) p) hr).trans (D.local_match s j j p hq hz)
  refine ⟨t,hm,?_⟩
  intro w hw
  apply TopCat.Presheaf.section_ext T.space.sheaf
  intro x hx
  exact D.match_germ hw hm hx hx hx

def Family.pull (s : Sections R.space U) : Sections T.space (D.pre U) :=
  (D.pull_exists s).exists.choose

theorem Family.match_pull (s : Sections R.space U) : D.Matches s (D.pull s) :=
  (D.pull_exists s).exists.choose_spec

theorem Family.pull_eq (s : Sections R.space U) (t : Sections T.space (D.pre U))
    (h : D.Matches s t) : D.pull s = t := (D.pull_exists s).unique (D.match_pull s) h

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent
