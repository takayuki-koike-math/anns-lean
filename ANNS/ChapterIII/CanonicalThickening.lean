module

public import ANNS.ChapterIII.ReductionFinite
public import ANNS.ChapterIII.NilpotenceBound

/-! # ANNS III.2.52. The canonical thickening over the reduction, in the sense of Oka.Stein -/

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

namespace ThickModel

open Reduction Oka Oka.Stein

theorem kills (h : IsComplexSpace R) (n : ℕ) (a : Sections R.space U)
    (ha : ∀ y, ∀ hy : y ∈ U, ∀ z ∈ (nil R).atPoint y ^ n, germAt R hy a * z = 0) :
    Kills (A := functions h) (R := structureSheaf R) (projection R) n (U := U) a := by
  induction n generalizing U with
  | zero =>
    change a = 0
    apply TopCat.Presheaf.section_ext R.space.sheaf U
    intro y hy
    have e := ha y hy 1 (by simp)
    rw [mul_one] at e
    exact e.trans (map_zero (germAt R hy)).symm
  | succ n ih =>
    intro V i b hb
    let t : Sections R.space V := b
    have ht := ((nil R).kernel_iff (U := V) t).mp hb
    apply ih (U := V) (R.space.presheaf.map (homOfLE i).op a * t)
    intro y hy z hz
    rw [map_mul,germAt_res,mul_assoc]
    apply ha y (i hy)
    rw [pow_succ']
    exact Ideal.mul_mem_mul ((nil R).germ_mem hy ht) hz

/-- No globally uniform exponent is needed, even if the space is noncompact. -/
def thickening (h : IsComplexSpace R) : Thickening (structureSheaf R) (functions h) where
  π := projection R
  comm := fun {U} ↦ (show ∀ a b : Sections R.space U, a * b = b * a from mul_comm)
  onto := fun a p hp ↦ onto h a p hp
  finite := finite h
  nil := by
    intro p
    obtain ⟨U,hp,n,hn⟩ := bound h p
    refine ⟨U,hp,n,kills h n (U := U) 1 ?_⟩
    intro y hy z hz
    rw [hn y hy,Ideal.mem_bot] at hz
    rw [hz,mul_zero]

end ThickModel

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
