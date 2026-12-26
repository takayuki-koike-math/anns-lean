module

public import ANNSUedaBridge.JetCohomologyTransport

/-! # ANNS IV.2.28. Closed direct image and its natural cohomology equivalence -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}


open Oka.Grauert.FiniteComparison
open Oka.Transfer (FiniteOver)

theorem finiteInclusion (J : DefiningIdeal R) : FiniteOver J.j where
  finite y := Set.Subsingleton.finite fun _ hx _ hz =>
    Subtype.ext ((show _ = y from hx).trans (show _ = y from hz).symm)
  closed y D h := by
    have hc : IsClosed (J.j '' (D : Set J.base)ᶜ) :=
      J.closed.isClosedMap_subtypeVal _ D.isOpen.isClosed_compl
    refine ⟨⟨_,hc.isOpen_compl⟩,?_,?_⟩
    · rintro ⟨x,hx,ex⟩
      exact hx (h ⟨x,ex⟩)
    · intro x hx
      by_contra hn
      exact hx ⟨x,hn,rfl⟩

abbrev pushed (j : X ⟶ Y) := TopCat.Sheaf.pushforward AddCommGrpCat.{0} j

def closedCohomology (j : X ⟶ Y) [T2Space X] (h : FiniteOver j) (q : ℕ) :
    groups X q ≅ pushed j ⋙ groups Y q :=
  NatIso.ofComponents (fun F => (cohomology h F q).toAddCommGrpIso) (by
    intro F G a
    ext x
    exact Oka.Grauert.FiniteComparison.natural h a q x)

theorem post_closed (j : X ⟶ Y) [T2Space X] (h : FiniteOver j) (q : ℕ)
    (D : ℕᵒᵖ ⥤ AbSheaf X)
    (a : IsIso (limit.post (D ⋙ pushed j) (groups Y q))) :
    IsIso (limit.post D (groups X q)) := by
  let e := closedCohomology j h q
  let _ : (pushed j).IsRightAdjoint :=
    ⟨_,⟨TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} j⟩⟩
  exact post_transfer D e.inv (by infer_instance) (fun _ => by infer_instance)
    (post_composite D (pushed j) (groups Y q) a)

end JetCohomology
end ANNS.ChapterIV.SteinLimit
