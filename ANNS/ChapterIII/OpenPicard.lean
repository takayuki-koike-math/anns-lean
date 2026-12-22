module

public import ANNS.ChapterIII.OpenManifoldComplete
public import ANNS.ChapterIII.PicardFrameClass
public import ANNS.ChapterIII.SteinSpaceNumbers

/-! # ANNS III.2, pp. 515 and 517–518. First Chern class on a Stein space and on an open Riemann surface. -/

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

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace OpenCurve

open Function OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison Descent
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

open Picard
open scoped ContinuousAtlas

variable (h : IsComplexSpace R) (hs : SteinSpace R)

include h hs in
theorem structure_vanish (j : ℕ) (hj : 0 < j) : Subsingleton (Hs (O R) j) :=
  (Cartan.vanishing_iff _ _).mp ((theorem_2_165 h hs h.coherent).2 j hj)

include hs in
theorem c1_bijective : Bijective (c1 h) := by
  let _ := structure_vanish h hs 1 (by decide)
  let _ := structure_vanish h hs 2 (by decide)
  constructor
  · intro L M he
    have hz : c1 h (L-M) = 0 := by rw [map_sub,he,sub_self]
    obtain ⟨u,hu⟩ := (c1_iff h _).mp hz
    rw [Subsingleton.elim u 0,map_zero] at hu
    exact sub_eq_zero.mp hu.symm
  intro z
  exact (obstruction_iff h z).mp (Subsingleton.elim _ _)

def steinPicard (hs : SteinSpace R) : Classes R ≃+ Hs (Z R) 2 :=
  AddEquiv.ofBijective (c1 h) (c1_bijective h hs)

theorem steinPicard_apply (L : Classes R) :
    steinPicard h hs L = c1 h L := rfl

include hs in
theorem forget_bijective : Bijective (Picard.forget h) := by
  let _ := h.hausdorff
  let _ := h.countable
  let _ := remark_2_30 h
  let e := ContinuousAtlas.chernAddEquiv R.space.toTopCat
  constructor
  · exact fun _ _ he => (c1_bijective h hs).1 ((Picard.c1_eq_iff h _ _).mpr he)
  intro z
  obtain ⟨L,hL⟩ := (c1_bijective h hs).2 (e z)
  exact ⟨L,e.injective ((c1_forget h L).symm.trans hL)⟩

variable [PreconnectedSpace R.space] [NoncompactSpace R.space] (m : IsComplexManifold R)
    (a : m.chart.atlas.Pure 1)

/-- The isomorphism in the paragraph after III.2.176, with the sign of (193). -/
def surfacePicard (a : m.chart.atlas.Pure 1) : Classes R ≃+ Hs (Z R) 2 :=
  steinPicard (example_2_31_i m) (QConvexity.RealModel.surface_stein m a)

theorem surfacePicard_apply (L : Classes R) :
    surfacePicard m a L = c1 (example_2_31_i m) L := rfl

theorem surfacePicard_topological (L : Classes R) :
    surfacePicard m a L = 0 ↔ Picard.forget (example_2_31_i m) L = 0 := by
  rw [surfacePicard_apply]
  exact mem_iff _ _

end OpenCurve

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
