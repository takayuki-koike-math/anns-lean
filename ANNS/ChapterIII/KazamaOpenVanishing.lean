module

public import ANNS.ChapterIII.KazamaPuncturedAtlas
public import ANNS.ChapterIII.KazamaOpenObstruction
public import ANNS.ChapterIII.TrivialLineSheaf

/-! # ANNS III.2.203. Vanishing for the holomorphic line used in the smooth Dolbeault complex -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Potentials

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ComplexGeometry ComplexTangent ANNS.ChapterII.Ringed
open ComplexGeometry.AnalyticGeometry ANNS.ChapterIII.Coherence

open ANNS.ChapterII ANNS.ChapterII.OrderedCech 
open ANNS.ChapterII.OrderedCech.Comparison ANNS.ChapterIII.Bumping
open HolBundle
attribute [local instance] has_ext
variable {X : Type} [TopologicalSpace X] (A : Atlas X)
variable {U W : Opens X}
set_option maxRecDepth 6000

abbrev holoSheaf : AbSheaf (TopCat.of X) :=
  (SheafOfModules.toSheaf A.scalarSheaf).obj (ProductBundle.bundle A 1).sheaf

theorem line_coherent (h : IsComplexSpace A.object) :
    Coherent (ProductBundle.bundle A 1).sheaf :=
  h.coherent.of_iso (ProductBundle.lineIso A).symm

theorem open_vanish (h : IsComplexSpace A.object) (s : SteinSpace (A.object.restrict U))
    (n : ℕ) (hn : 0 < n) :
    Subsingleton (Along.ambient (holoSheaf A) U n) :=
  acyclic (X:=OkaSpace.analytic h) (M:=(ProductBundle.bundle A 1).sheaf)
    ((coherent_iff_oka _).mp (line_coherent A h))
    ((Bump.open_stein_iff h).mpr s) n hn

open Suspension Suspension.Punctured
variable {a u : ℂ} (D : Windows a) (hu : ‖u‖ = 1)

theorem two_vanish (n : ℕ) (hn : 0 < n) :
    Subsingleton (Along.ambient (holoSheaf (model D hu)) (P D hu) n) ∧
    Subsingleton (Along.ambient (holoSheaf (model D hu)) (Q D hu) n) ∧
    Subsingleton (Along.ambient (holoSheaf (model D hu)) (PQ D hu) n) :=
  ⟨open_vanish _ (complex D hu) (left_stein D hu) n hn,
    open_vanish _ (complex D hu) (right_stein D hu) n hn,
    open_vanish _ (complex D hu) (overlap_stein D hu) n hn⟩

end ANNS.ChapterIII.Kazama.Potentials
