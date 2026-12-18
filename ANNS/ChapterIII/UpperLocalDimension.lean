module

public import ANNS.ChapterIII.ComponentMaximum
public import Mathlib.Topology.Semicontinuity.Basic

/-! # ANNS III.2.48. Upper semicontinuity of the local dimension including nonreduced spaces -/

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

namespace Dimension

open Branches
open scoped ENat

open Components
variable {p q : R.space}

theorem through_near (h : IsComplexSpace R) (p : R.space) :
    ∀ᶠ y in 𝓝 p, ∀ i, y ∈ family R i → p ∈ family R i := by
  filter_upwards [(family_finite h).iInter_compl_mem_nhds
    (fun i ↦ (family_properties h i).1) p] with y hy i hi
  exact by_contra fun hn ↦ (mem_iInter₂.mp hy i hn) hi

theorem dimension_near (h : IsComplexSpace R) (p : R.space) :
    ∀ᶠ y in 𝓝 p, localDim R y ≤ localDim R p := by
  filter_upwards [through_near h p] with y hy
  obtain ⟨i,hi,he⟩ := (maximum_components h y).2.1
  exact he.ge.trans ((maximum_components h p).2.2 ⟨i,hy i hi,rfl⟩)

theorem formula_161 (h : IsComplexSpace R) (p : R.space) :
    ∃ U : Opens R.space, p ∈ U ∧ ∀ y ∈ U, localDim R y ≤ localDim R p := by
  obtain ⟨N,hn,ho,hp⟩ := mem_nhds_iff.mp (dimension_near h p)
  exact ⟨⟨N,ho⟩,hp,fun _ hy ↦ hn hy⟩

theorem upper_semicontinuous (h : IsComplexSpace R) : UpperSemicontinuous (localDim R) :=
  fun p _ ht ↦ (dimension_near h p).mono fun _ hy ↦ hy.trans_lt ht

theorem upper_closed (h : IsComplexSpace R) (k : Value) :
    IsClosed {p | k ≤ localDim R p} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  exact (dimension_near h p).mono fun _ hy he ↦ hp (he.trans hy)

theorem integer_closed (h : IsComplexSpace R) (k : ℤ) :
    IsClosed {p | ∃ n : ℕ, localDim R p = n ∧ k ≤ (n : ℤ)} := by
  convert upper_closed h k.toNat using 1
  ext x
  obtain ⟨m,hm⟩ := local_finite h x
  constructor
  · rintro ⟨n,he,hk⟩
    change (k.toNat : Value) ≤ localDim R x
    rw [he]
    exact_mod_cast Int.toNat_le.mpr hk
  intro he
  change (k.toNat : Value) ≤ localDim R x at he
  rw [hm] at he
  exact ⟨m,hm,Int.toNat_le.mp (by exact_mod_cast he)⟩

theorem corollary_2_48 (h : IsComplexSpace R) :
    (∀ p : R.space, ∃ U : Opens R.space, p ∈ U ∧
      ∀ y ∈ U, localDim R y ≤ localDim R p) ∧
    UpperSemicontinuous (localDim R) ∧
    (∀ k : ℤ, IsClosed {p | ∃ n : ℕ, localDim R p = n ∧ k ≤ (n : ℤ)}) :=
  ⟨formula_161 h,upper_semicontinuous h,integer_closed h⟩

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
