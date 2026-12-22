module

public import ANNS.ChapterIII.UniformDirCut

/-! # ANNS III.2.176. Finite localization for compactly supported test functions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

def join (u v : X → ℝ) := u + (v - v*u)

omit [TopologicalSpace X] in
theorem join_mul (u v w : X → ℝ) :
    join u v * w = u*w + v*(w-u*w) := by unfold join; ring

theorem Cut.union {R : Set X} (hu : D.Cut S R u) (hv : D.Cut T R v) :
    D.Cut (S ∪ T) R (join u v) := by
  refine ⟨hu.toTest.add (hv.toTest.sub (hv.toTest.mul hu.toTest)),?_,?_,?_⟩
  · intro y
    obtain ⟨a,b⟩ := hu.bound y
    obtain ⟨c,d⟩ := hv.bound y
    change 0 ≤ u y + (v y - v y*u y) ∧ u y + (v y - v y*u y) ≤ 1
    constructor
    · nlinarith
    · nlinarith
  · apply closure_minimal _ ((isClosed_tsupport u).union (isClosed_tsupport v)) |>.trans
      (union_subset hu.inside hv.inside)
    intro y h
    by_contra he
    simp only [mem_union,not_or] at he
    exact h (by simp [join,nonzero_support he.1,nonzero_support he.2])
  · rintro y (h|h)
    · filter_upwards [hu.one y h] with z hz
      simp [join,hz]
    · filter_upwards [hv.one y h] with z hz
      simp [join,hz]

/-- Localize an additive assertion on tests to a finite family of individual chart domains. -/
theorem localize [T2Space X] (D : Surface A) (hk : IsCompact S) (he : S ⊆ T) (ho : IsOpen T)
    (P : (X → ℝ) → Prop) (hz : P 0)
    (ha : ∀ u v,P u → P v → P (u+v))
    (hl : ∀ i u,D.Test u → tsupport u ⊆ S → tsupport u ⊆ (D.c i).source → P u) :
    ∃ w,D.Cut S T w ∧ ∀ u,D.Test u → tsupport u ⊆ S → P (w*u) := by
  apply hk.induction_on (p:=fun R => ∃ w,D.Cut R T w ∧
    ∀ u,D.Test u → tsupport u ⊆ S → P (w*u))
  · refine ⟨0,⟨Test.zero D,fun _ => ⟨le_rfl,zero_le_one⟩,by simp,by simp⟩,?_⟩
    intro u _ _
    simpa using hz
  · rintro R W h ⟨w,hw,hp⟩
    exact ⟨w,{hw with one:=fun x hx => hw.one x (h hx)},hp⟩
  · rintro R W ⟨a,ha',pa⟩ ⟨b,hb,pb⟩
    refine ⟨_,ha'.union hb,fun u hu h => ?_⟩
    rw [join_mul]
    exact ha _ _ (pa u hu h) (pb _ (hu.sub (ha'.toTest.mul hu)) ((support_sub _ _).trans
      (union_subset h ((support_mul _ _).trans (inter_subset_right.trans h)))))
  · intro x hx
    obtain ⟨w,hw⟩ := D.cut_point (inter_mem (ho.mem_nhds (he hx))
      ((D.c x).open_source.mem_nhds (D.center x)))
    refine ⟨interior {y | w y = 1},mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds
      (mem_interior_iff_mem_nhds.mpr (hw.one x rfl))),w,⟨hw.toTest,hw.bound,
      hw.inside.trans inter_subset_left,?_⟩,?_⟩
    · exact fun y hy => mem_interior_iff_mem_nhds.mp hy
    exact fun u hu h => hl x _ (hw.toTest.mul hu) ((support_mul _ _).trans
      (inter_subset_right.trans h)) ((support_mul _ _).trans
      (inter_subset_left.trans (hw.inside.trans inter_subset_right)))

theorem cutoff [T2Space X] (D : Surface A) (hk : IsCompact S) (he : S ⊆ T) (ho : IsOpen T) :
    ∃ w,D.Cut S T w :=
  (D.localize hk he ho (fun _ => True) trivial (by simp) (by simp)).imp fun _ h => h.1

end Surface

end ANNS.ChapterIII.Uniformization
