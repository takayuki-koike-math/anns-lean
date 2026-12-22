module

public import ANNS.ChapterIII.DiskLocalExtension

/-! # ANNS III.2.88. Embedded quotient coordinates and upper semicontinuity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6100
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function
open scoped Topology ContDiff Classical
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry AnalyticGeometry.Potentials
open Plurisubharmonic.Space
variable {m n : ℕ} {D : Opens (H m)} {V : Opens (H n)}
    {R : LocRingSpC} {J : DefiningIdeal (model V)}
    {w : J.object.space → WithBot ℝ} {f : H n → WithBot ℝ} {x : H n} {p : J.object.space}

def coord (J : DefiningIdeal (model V)) (p : J.object.space) : H n :=
  (show V from J.j p).val

theorem coord_embedding (J : DefiningIdeal (model V)) :
    Topology.IsEmbedding (coord J) :=
  Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal

theorem coord_mem (p : J.object.space) : coord J p ∈ Euclidean.ambient J.support :=
  ⟨J.j p,p.property,rfl⟩

theorem coord_range (J : DefiningIdeal (model V)) :
    range (coord J) = Euclidean.ambient J.support := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact coord_mem p
  rintro ⟨p,hp,rfl⟩
  exact ⟨⟨p,hp⟩,rfl⟩

theorem coord_analytic (hc : J.IsCoherent) (p : J.object.space) :
    Oka.Second.AnalyticSetAt (Euclidean.ambient J.support) (coord J p) :=
  (Euclidean.analytic_iff (J.j p) J.support).mp
    (Branches.analytic_all.mp (AnalyticGeometry.analytic_support J hc.1) (J.j p))

def readCoord (J : DefiningIdeal (model V)) (w : J.object.space → WithBot ℝ) :
    H n → WithBot ℝ := Function.extend (coord J) w (fun _ => ⊥)

theorem read_coord (w : J.object.space → WithBot ℝ) (p : J.object.space) :
    readCoord J w (coord J p) = w p :=
  (coord_embedding J).injective.extend_apply w _ p

theorem upper_coord (hu : UpperSemicontinuous w) :
    UpperSemicontinuousOn (readCoord J w) (Euclidean.ambient J.support) := by
  rw [← coord_range]
  rintro _ ⟨p,rfl⟩ b hb
  rw [read_coord] at hb
  rw [← (coord_embedding J).map_nhds_eq p,eventually_map]
  filter_upwards [hu p b hb] with z hz
  simpa only [read_coord] using hz

end ANNS.ChapterIII.DiskExtension
