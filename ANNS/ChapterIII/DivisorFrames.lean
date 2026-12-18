module

public import ANNS.ChapterIII.DivisorLocalFrame
public import ANNS.ChapterIII.DivisorModuleSheaf

/-! # ANNS III.2.65. Frames indexed by all local meromorphic equations and rank one -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Twist

variable {D E : Divisor R} {f g : (M R U)ˣ} {s t : M R U}

open RankDescent
open ANNS.ChapterII.Ringed.Descent.Frame (sec resM resR)

def chart (hf : Defines D f) : Triv (sheaf D) U 1 where
  coord {T} h := (coord (hf.res h)).trans
    (LinearEquiv.funUnique (Fin 1) (Sections R.space T) (Sections R.space T)).symm
  res h i a _ := coord_cut (hf.res h) i a

/-- All local presentations may be used together. -/
structure Equation (D : Divisor R) where
  domain : Opens R.space
  funit : (M R domain)ˣ
  defines : Defines D funit

theorem at_point (D : Divisor R) (x : R.space) : ∃ e : Equation D, x ∈ e.domain := by
  obtain ⟨V,hx,g,hg⟩ := local_equation D x
  exact ⟨⟨V,g,hg⟩,hx⟩

def frames (D : Divisor R) : Frames (sheaf D) 1 where
  I := Equation D
  U := Equation.domain
  cover := eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr (at_point D x)
  e i := chart i.defines

theorem rank (D : Divisor R) : Modules.Rank (sheaf D) 1 := (frames D).rank

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
