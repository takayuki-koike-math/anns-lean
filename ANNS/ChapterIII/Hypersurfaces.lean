module

public import ANNS.ChapterIII.LocalCodimension
public import ANNS.ChapterIII.ReductionOfQuotient

/-! # ANNS III.2.51. Global codimension, pure codimension and complex hypersurfaces -/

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

def codim (R : LocRingSpC) (A : Set R.space) : ℕ∞ := ⨅ p : A, (atPoint R A p.val : ℕ∞)

def PureCodim (R : LocRingSpC) (A : Set R.space) (n : ℕ) : Prop :=
  ∀ x ∈ A, atPoint R A x = n

def Hypersurface (R : LocRingSpC) (A : Set R.space) : Prop :=
  IsComplexManifold R ∧ AnalyticSubset R A ∧ PureCodim R A 1

theorem definition_2_51 (R : LocRingSpC) (A : Set R.space) (n : ℕ) :
    codim R A = ⨅ p : A, (atPoint R A p.val : ℕ∞) ∧
    (PureCodim R A n ↔ ∀ x ∈ A, atPoint R A x = n) ∧
    (Hypersurface R A ↔ IsComplexManifold R ∧ AnalyticSubset R A ∧ PureCodim R A 1) :=
  ⟨rfl,Iff.rfl,Iff.rfl⟩

theorem global_le (hx : x ∈ A) : codim R A ≤ atPoint R A x :=
  iInf_le (fun y : A ↦ (atPoint R A y.val : ℕ∞)) ⟨x,hx⟩

theorem le_global {c : ℕ∞} (h : ∀ x ∈ A, c ≤ atPoint R A x) : c ≤ codim R A :=
  le_iInf fun p ↦ h p.val p.property

theorem attained (h : A.Nonempty) : ∃ x ∈ A, codim R A = atPoint R A x := by
  obtain ⟨y,hy⟩ := h
  have hn : ∃ n, ∃ x ∈ A, atPoint R A x = n := ⟨_,y,hy,rfl⟩
  obtain ⟨x,hx,e⟩ := Nat.find_spec hn
  refine ⟨x,hx,le_antisymm (global_le hx) (le_global fun z hz ↦ ?_)⟩
  rw [e]
  exact_mod_cast Nat.find_min' hn ⟨z,hz,rfl⟩

theorem PureCodim.global_eq (ha : PureCodim R A n) (he : A.Nonempty) :
    codim R A = n := by
  obtain ⟨x,hx,h⟩ := attained he
  rw [h,ha x hx]

theorem closed_support (J : DefiningIdeal R) :
    codim R (radical J).support = codim R J.support ∧
    (PureCodim R (radical J).support n ↔ PureCodim R J.support n) ∧
    (Hypersurface R (radical J).support ↔ Hypersurface R J.support) := by
  rw [Reduction.radical_support]
  exact ⟨rfl,Iff.rfl,Iff.rfl⟩

end Codimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
