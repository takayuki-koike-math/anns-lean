module

public import Oka.ForsterInjection

/-! Pushing a restricted module to a chart and comparing its stalks back in the original space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank StalkModule
variable {X Y : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}
variable {U Q : Opens X} {V W : Opens Y} {I : Type} [Fintype I]

namespace Direct
variable (j : OpenPart.space U ⟶ Y)

abbrev sheaf (M : SheafOfModules.{0} X.R) := push j.lift.σ (Open.restrict U M)

theorem coherent (h : ClosedImmersion j) (m : Coherent X.R M) :
    Coherent Y.R (sheaf j M) :=
  Split.direct_coherent (Open.coherent U m) j h.proper

def send (s : Sec M ⊤) : Sec (sheaf j M) ⊤ :=
  (upstairs j.lift.σ (Open.restrict U M) ⊤).symm
    ((Open.sec U M _).symm (rst M le_top s))

variable (p : U)

def back : Y.LocalRing (j.base p) →+* X.LocalRing p.val :=
  (StalkRing.fromOpen X.R U p).toRingHom.comp (j.stalkMap p)

def restore : G Y.scalars (sheaf j M) (j.base p) →+ G X.scalars M p.val :=
  (StalkModule.fromOpen X.scalars M U p).toLinearMap.toAddMonoidHom.comp
    (Ringed.toGerm j.lift.σ Y.scalars (OpenPart.space U).scalars p)

theorem injective (h : ClosedImmersion j) :
    Function.Injective (restore (M := M) j p) :=
  (StalkModule.fromOpen X.scalars M U p).injective.comp
    (direct_injective j h.closed.isEmbedding.isInducing p)

theorem onto (h : ClosedImmersion j) : Function.Surjective (back j p) :=
  (StalkRing.fromOpen X.R U p).surjective.comp (h.onto p)

theorem restore_act (z : Y.LocalRing (j.base p)) (w : G Y.scalars (sheaf j M) (j.base p)) :
    restore j p (act z w) = act (back j p z) (restore j p w) := by
  have e := Ringed.toGerm_act (N := Open.restrict U M) j.lift.σ Y.scalars
    (OpenPart.space U).scalars p z w
  rw [Ringed.pull_eq] at e
  refine (congrArg (StalkModule.fromOpen X.scalars M U p) e).trans ?_
  exact StalkModule.fromOpen_act X.scalars M U p _ _

theorem restore_global (s : Sec M ⊤) :
    restore j p (atGerm (send j s) (j.base p)) = atGerm s p.val := by
  have e := Ringed.toGerm_germ (N := Open.restrict U M) j.lift.σ Y.scalars
    (OpenPart.space U).scalars p (U := ⊤) trivial (send j s)
  refine (congrArg (StalkModule.fromOpen X.scalars M U p) e).trans ?_
  exact (StalkModule.fromOpen_germ X.scalars M U p (L := pre j.base ⊤)
    trivial (rst M le_top s)).trans (ComplexStalk.at_res X.scalars _ _ _)

end Direct
end Oka.Grauert.Forster
