module

public import ANNS.ChapterIII.KazamaProjection
public import ANNS.ChapterIII.CurveChart

/-! # ANNS III.2.198. One-dimensional coordinate neighborhoods on the base -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 945000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.BaseCurve

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) {x y : ℂ × ℂ}
variable {C D : Set ℂ}

open Hypersurface (plane)

structure Slice (a : ℂ) where
  D : Set ℂ
  op : IsOpen D
  small : ∃ r : ℝ, 0 < r ∧ D ⊆ annulus r (‖a‖*r)

def sliceOf (p : 0 < r) (j : R ≤ ‖a‖*r) : Slice a :=
  ⟨annulus r R,annulus_open r R,r,p,fun _ hx => ⟨hx.1,hx.2.trans_le j⟩⟩

theorem Slice.nz (S : Slice a) (hz : z ∈ S.D) : z ≠ 0 := by
  obtain ⟨_,p,i⟩ := S.small
  exact norm_pos_iff.mp (p.trans (i hz).1)

theorem Slice.sub (S : Slice a) : S.D ⊆ (starPlane : Set ℂ) :=
  fun _ hz => star_mem.mpr (S.nz hz)

theorem Slice.inj (S : Slice a) : InjOn (q A) S.D := by
  obtain ⟨_,p,i⟩ := S.small
  exact (q_inj A p le_rfl).mono i

def area (S : Slice a) : Opens (Curve A) :=
  ⟨q A '' S.D,q_open A S.op S.sub⟩

def param (S : Slice a) : OpenPartialHomeomorph ℂ (Curve A) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    (Set.InjOn.toPartialEquiv (q A) S.D (S.inj A))
    ((q_cont A).mono S.sub) (q_map_open A S.op S.sub) S.op

def frame (S : Slice a) : Chart (Curve A) :=
  ⟨1,(param A S).symm.transHomeomorph plane.symm.toHomeomorph⟩

theorem frame_source (S : Slice a) :
    (frame A S).e.source = (area A S : Set (Curve A)) := rfl

theorem frame_target (S : Slice a) :
    (frame A S).e.target = plane ⁻¹' S.D := rfl

theorem frame_inverse (S : Slice a) (v : H 1) :
    (frame A S).e.symm v = q A (plane v) := rfl

theorem in_area (S : Slice a) (hz : z ∈ S.D) : q A z ∈ area A S := ⟨z,hz,rfl⟩

theorem frame_apply (S : Slice a) (hz : z ∈ S.D) :
    (frame A S).e (q A z) = plane.symm z :=
  congrArg plane.symm ((param A S).left_inv hz)

def leftSlice : Slice a := sliceOf A.pos A.width.le
def rightSlice : Slice a := sliceOf A.mpos (top_bound A)
def commonSlice : Slice a :=
  ⟨annulus A.m A.M ∪ annulus A.l A.h,(annulus_open _ _).union (annulus_open _ _),
    A.l,A.pos,by
      rintro _ (h|h)
      · exact ⟨A.lm.trans h.1,h.2.trans A.width⟩
      exact ⟨h.1,h.2.trans (A.below.trans A.width)⟩⟩

abbrev leftOpen := area A (leftSlice A)
abbrev rightOpen := area A (rightSlice A)
abbrev bothOpen := leftOpen A ⊓ rightOpen A
abbrev fullOpen := leftOpen A ⊔ rightOpen A

theorem fullOpen_eq : fullOpen A = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨z,i,j,rfl⟩ := q_repr A v
  by_cases h : ‖z‖ < A.M
  · exact Or.inl ⟨z,⟨A.seam.trans_le i,h⟩,rfl⟩
  exact Or.inr ⟨z,⟨A.middle.trans_le (not_lt.mp h),j⟩,rfl⟩

theorem has_frame (v : Curve A) : ∃ S : Slice a, v ∈ area A S := by
  have h : v ∈ fullOpen A := by rw [fullOpen_eq];trivial
  rcases h with h|h
  · exact ⟨leftSlice A,h⟩
  exact ⟨rightSlice A,h⟩

end ANNS.ChapterIII.Kazama.Suspension.BaseCurve
