module

public import ANNS.ChapterIII.KazamaLinearRestriction
public import ANNS.ChapterIII.KazamaSheafRestriction
public import ANNS.ChapterIII.KazamaTubes

/-! # ANNS III.2.200. The actual cohomology of arbitrary open subsets and its restriction maps -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1440000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)
open ANNS.ChapterIII.Coherence
attribute [local instance] sheafModule
open ANNS.ChapterII
variable {b : Bool}

abbrev openGroup (W : Opens (Total A hu)) := Bump.H (ringModule A hu) W 1
abbrev openModule (W : Opens (Total A hu)) : Module ℂ (openGroup A hu W) :=
  Bump.scalars (ringModule A hu) W 1

attribute [local instance] openModule

def cutOpen (h : L ≤ W) : openGroup A hu W →ₗ[ℂ] openGroup A hu L :=
  linearRestriction (X:=base A hu) (ringModule A hu) h 1

theorem cutOpen_apply (h : L ≤ W) (x : openGroup A hu W) :
    cutOpen A hu h x = Bump.restriction (complexSpace A hu) (ringModule A hu) h 1 x := rfl

theorem cutOpen_self (x : openGroup A hu W) :
    cutOpen A hu (le_refl W) x = x :=
  restriction_refl (X:=base A hu) (M:=ringModule A hu) (P:=W) (n:=1) x

theorem cutOpen_comp {T : Opens (Total A hu)} (h : L ≤ W) (i : T ≤ L) (x : openGroup A hu W) :
    cutOpen A hu i (cutOpen A hu h x) = cutOpen A hu (i.trans h) x :=
  (restrictDerived_comp (X:=base A hu) (M:=ringModule A hu) (n:=1) i h x).symm

def openCongr (e : W = L) : openGroup A hu W ≃ₗ[ℂ] openGroup A hu L :=
  { cutOpen A hu e.ge with
    invFun := cutOpen A hu e.le
    left_inv := fun x => (cutOpen_comp A hu e.ge e.le x).trans (cutOpen_self A hu x)
    right_inv := fun x => (cutOpen_comp A hu e.le e.ge x).trans (cutOpen_self A hu x) }

theorem cutOpen_domain (h : V ≤ U) (x : sheafH A hu U 1) :
    cutOpen A hu (domain_mono A hu h) x = restriction A hu h 1 x := rfl

def toCoker : openGroup A hu (domain A hu U) ≃ₗ[ℂ] Coker (c hu) :=
  firstCohomology A hu c

theorem toCoker_res (d : Circular V) (h : V ≤ U) (x : openGroup A hu (domain A hu U)) :
    toCoker A hu d (cutOpen A hu (domain_mono A hu h) x) =
      Kazama.res (c hu) (d hu) h (toCoker A hu c x) :=
  sheafOne_natural A hu c d h x

end ANNS.ChapterIII.Kazama.Suspension
