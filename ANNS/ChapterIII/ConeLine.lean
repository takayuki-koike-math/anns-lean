module

public import ANNS.ChapterIII.ConeDimension
public import ANNS.ChapterIII.ConeAxisPull
public import ANNS.ChapterIII.ClosedSmoothLocus
public import ANNS.ChapterIII.RetractionImage

/-! # ANNS III.2.68. Analyticity, irreducibility and smoothness of the vertical line with reduced structure -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

open Principal Along SmoothLocus

theorem line_image : coverMap.val.base '' (Node.axis 0) = QuadraticCone.line := by
  ext p
  refine ⟨?_,fun h ↦ ?_⟩
  · rintro ⟨w,hw,rfl⟩
    exact (above_line w).mpr hw
  obtain ⟨w,rfl⟩ := onto p
  exact ⟨w,(above_line w).mp h,rfl⟩

theorem irreducible_line : Components.Irreducible X QuadraticCone.line :=
  line_image ▸ Components.Irreducible.image coverMap (PlaneCusp.axis_irreducible 0)

theorem zero_coordinate : QuadraticCone.line = zerosOf X (coordinate 0) := by
  ext p
  rw [on_line,mem_zerosOf,value]

theorem analytic_line : AnalyticSubset X QuadraticCone.line :=
  zero_coordinate.symm ▸ analytic_zeros (Family.ofSection X (coordinate 0))

def embed (t : H 1) : H 3 := ![0,t 0,0]
def project (p : H 3) : H 1 := fun _ ↦ p 1

theorem embed_regular : (plain 1).Regular A embed := by
  intro t
  apply regular_plain.mpr
  apply plain_iff.mpr
  apply (analyticAt_pi_iff (f := fun i z ↦ embed z i)).mpr
  intro i
  fin_cases i
  · exact analyticAt_const
  · exact Oka.Grauert.Coordinate.analytic_coord 0 t
  · exact analyticAt_const

theorem project_regular : A.Regular (plain 1) project := by
  intro p
  apply regular_plain.mpr
  apply plain_iff.mpr
  exact (analyticAt_pi_iff (f := fun i z ↦ project z i)).mpr
    (fun _ ↦ Oka.Grauert.Coordinate.analytic_coord 1 p)

theorem retract : Function.LeftInverse project embed :=
  fun w ↦ funext fun i ↦ congrArg w (Subsingleton.elim 0 i)

theorem embed_image : Set.range embed = J.j '' QuadraticCone.line := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    have h : embed t ∈ cone := by
      change (0:ℂ) * t 0 = 0 ^ 2
      ring
    exact ⟨⟨embed t,support.ge h⟩,⟨rfl,rfl⟩,rfl⟩
  rintro ⟨p,hp,rfl⟩
  refine ⟨project (point p),?_⟩
  change embed (project (point p)) = point p
  funext i
  fin_cases i
  · exact hp.1.symm
  · rfl
  · exact hp.2.symm

theorem smooth_line (p : X.space) (hp : p ∈ QuadraticCone.line) :
    SmoothLocus.At X QuadraticCone.line p 1 := by
  apply (SmoothLocus.closed_iff J _ p).mp
  obtain ⟨t,e⟩ := embed_image.ge (Set.mem_image_of_mem J.j hp)
  have hm := of_embedding (section_embedding embed_regular project_regular retract)
    t ((plain 1).pure_iff.mpr (plain_pure 1) t)
  rw [embed_image,e] at hm
  exact hm

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
