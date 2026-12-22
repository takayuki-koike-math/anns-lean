module

public import ANNS.ChapterIII.KazamaOpenGroup

/-! # ANNS III.2.200. Direct limits over all open neighborhoods, with and without the centre -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1030000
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
attribute [local instance] openModule

variable (b : Bool)

abbrev localGroup (W : Around A hu) : Type := ↥(openGroup A hu (part A hu b W))

def germRes (W L : Around A hu) (h : W ≤ L) : localGroup A hu b W →ₗ[ℂ] localGroup A hu b L :=
  cutOpen A hu (part_mono A hu b h)

theorem step_self (W : Around A hu) (x : localGroup A hu b W) :
    germRes A hu b W W le_rfl x = x := cutOpen_self A hu x

theorem step_comp (W L T : Around A hu) (h : W ≤ L) (k : L ≤ T)
    (x : localGroup A hu b W) :
    germRes A hu b L T k (germRes A hu b W L h x) = germRes A hu b W T (h.trans k) x :=
  cutOpen_comp A hu (part_mono A hu b h) (part_mono A hu b k) x

instance directedNeighborhood :
    DirectedSystem (localGroup A hu b) (fun W L h => ⇑(germRes A hu b W L h)) where
  map_self _ x := step_self A hu b _ x
  map_map _ _ _ _ _ x := step_comp A hu b _ _ _ _ _ x

abbrev neighborhoodLimit := Module.DirectLimit (localGroup A hu b) (germRes A hu b)

def germ (W : Around A hu) : localGroup A hu b W →ₗ[ℂ] neighborhoodLimit A hu b :=
  Module.DirectLimit.of ℂ (Around A hu) (localGroup A hu b) (germRes A hu b) W

theorem germ_step (W L : Around A hu) (h : W ≤ L) (x : localGroup A hu b W) :
    germ A hu b L (germRes A hu b W L h x) = germ A hu b W x :=
  Module.DirectLimit.of_f

theorem of_neighborhood (x : neighborhoodLimit A hu b) :
    ∃ W s, germ A hu b W s = x :=
  Module.DirectLimit.exists_of (G:=localGroup A hu b) (f:=germRes A hu b) x

theorem zero_on_smaller {W : Around A hu} {x : localGroup A hu b W}
    (e : germ A hu b W x = 0) :
    ∃ L, ∃ h : W ≤ L, germRes A hu b W L h x = 0 :=
  Module.DirectLimit.of.zero_exact (G:=localGroup A hu b) (f:=germRes A hu b) (i:=W) (x:=x) e

end ANNS.ChapterIII.Kazama.Suspension
