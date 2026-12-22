module

public import Oka.OpenRestriction
public import ANNS.ChapterII.CompactOpenComparison

/-! # The two open restrictions. Comparison by uniqueness of the left adjoint -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1010000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology.TraceOpen

open ANNS.ChapterII ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open Oka.Stein.Open Set
variable {X : Type} [TopologicalSpace X] (U : Opens X)

abbrev push := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (Trace.incl (X := TopCat.of X) (U : Set X))

theorem expand (V : Opens U) : V ≤ down U (up U V) :=
  fun x hx ↦ (up_mem U x).mpr hx

def orderAdj : inc U ⊣ Opens.map (Trace.incl (X := TopCat.of X) (U : Set X)) where
  unit := { app := fun V ↦ homOfLE (expand U V), naturality := by intros; apply Subsingleton.elim }
  counit := { app := fun V ↦ homOfLE (cut U V), naturality := by intros; apply Subsingleton.elim }
  left_triangle_components := fun _ ↦ Subsingleton.elim _ _
  right_triangle_components := fun _ ↦ Subsingleton.elim _ _

def adj : ab U ⊣ push U :=
  let _ : (inc U).IsContinuous (Opens.grothendieckTopology (TopCat.of (U : Set X)))
      (Opens.grothendieckTopology (TopCat.of X)) := inc_cont U
  let _ : (Opens.map (Trace.incl (X := TopCat.of X) (U : Set X))).IsContinuous
      (Opens.grothendieckTopology (TopCat.of X))
      (Opens.grothendieckTopology (TopCat.of (U : Set X))) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map (Trace.incl (X := TopCat.of X) (U : Set X))
    · exact coverPreserving_opens_map (Trace.incl (X := TopCat.of X) (U : Set X))
  (orderAdj U).sheafPushforwardContinuous (Opens.grothendieckTopology (TopCat.of (U : Set X)))
    (Opens.grothendieckTopology (TopCat.of X))

def restrictIso (F : AbSheaf (TopCat.of X)) :
    Trace.inv (U : Set X) F ≅ (ab U).obj F :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat
    (Trace.incl (X := TopCat.of X) (U : Set X))).leftAdjointUniq (adj U)).app F

end ANNS.ChapterIII.SectionTopology.TraceOpen





