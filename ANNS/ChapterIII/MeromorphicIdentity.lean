module

public import ANNS.ChapterIII.DivisorOnQuotient

/-! # ANNS III.2.65. On a connected open set of a manifold a meromorphic section is zero or a meromorphic unit -/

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

namespace Fractions

open LocalEquation
open scoped nonZeroDivisors

def zeroSet (f : M R U) := {p : U | f.val p = 0}

theorem open_zero (f : M R U) : IsOpen (zeroSet f) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨V,hp,i,e⟩ := local_zero f p.property hp
  refine mem_of_superset ((V.isOpen.preimage continuous_subtypeVal).mem_nhds
    (show p ∈ Subtype.val ⁻¹' (V : Set R.space) from hp)) ?_
  intro y hy
  exact congrArg (atPoint R (U := V) ⟨y.val,hy⟩) e

theorem closed_zero (h : IsComplexManifold R) (f : M R U) : IsClosed (zeroSet f) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨V,hv,i,a,b,hb,he⟩ := local_rep f p
  have ha : germAt R hv a ≠ 0 := by
    intro hz
    have hu := invertible_iff.mpr (hb ⟨_,hv⟩)
    apply hp
    change f.val p = 0
    apply hu.mul_left_inj.mp
    exact (he ⟨_,hv⟩).trans (by
      change embed _ (germAt R hv a) = _
      rw [hz,map_zero,zero_mul])
  have hh : Tendsto (Subtype.val : U → R.space) (𝓝 p) (𝓝 p.val) :=
    continuous_subtypeVal.continuousAt
  filter_upwards [hh (V.isOpen.mem_nhds hv),hh.eventually (Principal.nonzero_near h hv ha)]
    with y hy hy'
  intro hz
  apply hy' hy
  apply injective _
  have h0 : f.val y * imageAt R (U := V) ⟨y.val,hy⟩ b = imageAt R (U := V) ⟨y.val,hy⟩ a :=
    he ⟨y.val,hy⟩
  change f.val y = 0 at hz
  rw [hz,zero_mul] at h0
  rw [map_zero]
  exact h0.symm

theorem zero_or_unit (h : IsComplexManifold R) [PreconnectedSpace U] (f : M R U) :
    f = 0 ∨ IsUnit f := by
  rcases isClopen_iff.mp (show IsClopen (zeroSet f) from ⟨closed_zero h f,open_zero f⟩) with he | he
  · right
    apply (unit_iff f).mpr
    intro p
    let := ((corollary_2_5 h).2 p.val).2.1
    exact isUnit_iff_ne_zero.mpr fun hz ↦
      (show p ∉ zeroSet f from he.symm ▸ notMem_empty _) hz
  exact Or.inl (ext fun p ↦ (show p ∈ zeroSet f by rw [he];trivial))

end Fractions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
