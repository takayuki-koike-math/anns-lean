module

public import ANNS.ChapterIII.DimensionReduction
public import ANNS.ChapterIII.ReductionSpace

/-! # ANNS III.2.51. Local codimension and formula (162) in natural numbers -/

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

namespace Codimension

open Dimension
open scoped ENat

def natDim (d : Value) : ℕ := (d.unbotD 0).toNat

theorem natDim_nat (n : ℕ) : natDim n = n := by simp [natDim]

def ambient (R : LocRingSpC) (x : R.space) := natDim (localDim R x)

def inside (R : LocRingSpC) (A : Set R.space) (x : R.space) :=
  natDim (ofGerm R x (setGerm R x A))

def atPoint (R : LocRingSpC) (A : Set R.space) (x : R.space) : ℕ :=
  ambient R x - inside R A x

theorem cast_ambient (h : IsComplexSpace R) (x : R.space) :
    (ambient R x : Value) = localDim R x := by
  obtain ⟨n,e⟩ := local_finite h x
  rw [ambient,e,natDim_nat]

theorem cast_inside (h : IsComplexSpace R) (ha : AnalyticSubset R A) (hx : x ∈ A) :
    (inside R A x : Value) = ofGerm R x (setGerm R x A) := by
  let p : (vanishing R A).base := ⟨x,(support_vanishing ha).ge hx⟩
  have e : localDim (vanishing R A).object p = ofGerm R x (setGerm R x A) :=
    closed_germ A p
  rw [inside,← e]
  exact cast_ambient (Reduction.canonical h ha).2.1 p

theorem inside_le (h : IsComplexSpace R) (ha : AnalyticSubset R A) (hx : x ∈ A) :
    inside R A x ≤ ambient R x := by
  have hl : (inside R A x : Value) ≤ (ambient R x : Value) := by
    rw [cast_inside h ha hx,cast_ambient h]
    exact ringKrullDim_quotient_le _
  exact_mod_cast hl

theorem formula_162 (h : IsComplexSpace R) (ha : AnalyticSubset R A) (hx : x ∈ A) :
    atPoint R A x = ambient R x - inside R A x ∧
    (atPoint R A x : Value) + ofGerm R x (setGerm R x A) = localDim R x := by
  refine ⟨rfl,?_⟩
  rw [← cast_ambient h,← cast_inside h ha hx,← Nat.cast_add,atPoint,
    Nat.sub_add_cancel (inside_le h ha hx)]

theorem atPoint_eq (hr : localDim R x = n) (ha : ofGerm R x (setGerm R x A) = m) :
    atPoint R A x = n - m := by
  rw [atPoint,ambient,inside,hr,ha,natDim_nat,natDim_nat]

end Codimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
