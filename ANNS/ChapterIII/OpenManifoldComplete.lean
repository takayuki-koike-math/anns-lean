module

public import ANNS.ChapterIII.OpenManifoldCompleteCore

public import ANNS.ChapterIII.HermitianTrace
public import ANNS.ChapterIII.HarmonicEnergy
public import ANNS.ChapterI.GreeneTheorem
public import ANNS.ChapterIII.CompactQComplete

/-! # ANNS III.2.154. Strong n-completeness without any Kähler hypothesis -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2730000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.RealModel

open ANNS.GreeneWu ANNS.RiemannianDensity Bundle ComplexGeometry
open scoped Bundle ContDiff Manifold Topology
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 65536
set_option backward.defeqAttrib.useBackward true
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} (d : A.Pure n)
open Set ANNS.ChapterII ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Exhaustion ANNS.ChapterIII.Coherence
open ANNS.GreeneWu.Beltrami

variable {S : LocRingSpC} [PreconnectedSpace S.space] [NoncompactSpace S.space]

theorem surface_stein (m : IsComplexManifold S) (a : m.chart.atlas.Pure 1) :
    SteinSpace S :=
  (strong_one_stein (example_2_31_i m)).mp (open_surface m a)

theorem surface_cartan (m : IsComplexManifold S) (a : m.chart.atlas.Pure 1)
    {M : SheafOfModules.{0} (structureSheaf S)} (l : Coherent M) :
    Cartan.GlobalGeneration M ∧ Cartan.PositiveVanishing M :=
  cartan (example_2_31_i m) (surface_stein m a) l

end ANNS.ChapterIII.QConvexity.RealModel
