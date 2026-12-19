module

public import ANNS.ChapterIII.CuspLelong
public import ANNS.ChapterIII.BoundedLelongShift

/-! # ANNS III.2.103. Empty interior of an analytic set implies positive codimension at every point -/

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

namespace Siu

open Branches Dimension AnalyticGeometry.Codimension
open Weil (Component)
open Atlas.Potential
open scoped ENat

variable {h : IsComplexManifold R} {a : h.chart.atlas.Pure n} {c b : ℝ}
    {P Q : Component R} {S T₀ : Global h.chart.atlas}

theorem germ_ne (h : IsComplexSpace R) (ha : AnalyticSubset R A)
    (he : interior A = ∅) (x : R.space) : germIdeal R x (setGerm R x A) ≠ ⊥ := by
  intro hz
  have ht := zero_germ_inverse h (analytic_germ ha x)
  rw [hz,zero_bot] at ht
  have hm : x ∈ interior A :=
    mem_interior_iff_mem_nhds.mpr (((set_le (A := univ)).mp ht.le).mono
      fun _ hy ↦ hy (mem_univ _))
  simp [he] at hm

theorem codim_pos (h : IsComplexManifold R) (ha : AnalyticSubset R A)
    (he : interior A = ∅) (hx : x ∈ A) : 1 ≤ atPoint R A x := by
  have hs := example_2_31_i h
  obtain ⟨p,_⟩ := (h.chart.at_dimension x).patch
  let _ : IsDomain (LocalRing R x) := p.domain
  have hd : ofGerm R x (setGerm R x A) + 1 ≤ localDim R x :=
    (Jacobian.dimension_drop (bot_lt_iff_ne_bot.mpr (germ_ne hs ha he x))).trans
      (ringKrullDim_quotient_le _)
  rw [← cast_ambient hs,← cast_inside hs ha hx,← Nat.cast_succ] at hd
  have hh : Codimension.inside R A x + 1 ≤ ambient R x := by exact_mod_cast hd
  rw [atPoint]
  omega

theorem codim_global (h : IsComplexManifold R) (ha : AnalyticSubset R A)
    (he : interior A = ∅) : 1 ≤ codim R A :=
  le_global fun _ hx ↦ by exact_mod_cast codim_pos h ha he hx

theorem codim_mono (h : IsComplexSpace R) (ha : AnalyticSubset R A) (hb : AnalyticSubset R B)
    (hs : A ⊆ B) (hx : x ∈ A) : atPoint R B x ≤ atPoint R A x := by
  have hl := germ_mono x ((set_le (A := A) (B := B)).mpr
    (Eventually.of_forall fun _ ↦ fun hy ↦ hs hy))
  rw [← cast_inside h ha hx,← cast_inside h hb (hs hx)] at hl
  exact Nat.sub_le_sub_left (by exact_mod_cast hl) _

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
