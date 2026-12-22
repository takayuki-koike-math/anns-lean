module

public import ANNS.ChapterIII.UniformDirTransfer

/-! # ANNS III.2.176. Smooth test functions subordinate to small open sets. -/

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

theorem Test.sub (hu : D.Test u) (hv : D.Test v) : D.Test (u-v) :=
  ⟨fun x => (hu.smooth x).sub (hv.smooth x),hu.compact.sub hv.compact⟩

theorem Test.mul (hu : D.Test u) (hv : D.Test v) : D.Test (u*v) :=
  ⟨fun x => (hu.smooth x).mul (hv.smooth x),hu.compact.mul_right⟩

theorem nonzero_support {u : X → ℝ} (hx : x ∉ tsupport u) : u x = 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds

theorem support_mul (u v : X → ℝ) : tsupport (u*v) ⊆ tsupport u ∩ tsupport v := by
  apply closure_minimal _ ((isClosed_tsupport _).inter (isClosed_tsupport _))
  exact fun x h => ⟨subset_closure (fun hu => h (by simp [hu])),
    subset_closure (fun hv => h (by simp [hv]))⟩

theorem support_sub (u v : X → ℝ) : tsupport (u-v) ⊆ tsupport u ∪ tsupport v := by
  apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro x h
  by_contra he
  simp only [mem_union,not_or] at he
  exact h (by simp [nonzero_support he.1,nonzero_support he.2])

structure Cut (D : Surface A) (S T : Set X) (u : X → ℝ)  : Prop extends D.Test u where
  bound : ∀ x,u x ∈ Icc (0:ℝ) 1
  inside : tsupport u ⊆ T
  one : ∀ x ∈ S,u =ᶠ[𝓝 x] 1

theorem cut_point [T2Space X] (D : Surface A) (hx : T ∈ 𝓝 x) :
    ∃ u,D.Cut {x} T u := by
  let e := D.c x
  have he := D.center x
  obtain ⟨r,hr,ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (e.open_target.mem_nhds (e.map_source he)) (e.tendsto_symm he hx))
  let v : ContDiffBump (e x) := ⟨r/2,r,by positivity,by linarith⟩
  have hn : tsupport ⇑v ⊆ e.target ∩ e.symm ⁻¹' T := by rw [v.tsupport_eq]; exact ht
  have hv := hn.trans inter_subset_left
  refine ⟨move e.symm v,pull_test v.contDiff v.hasCompactSupport hv,?_,?_,?_⟩
  · intro y
    by_cases h : y ∈ e.source
    · rw [(move_eq (u:=⇑v) (e:=e.symm) h).eq_of_nhds]
      exact ⟨v.nonneg,v.le_one⟩
    rw [move,indicator_of_notMem (show y ∉ e.symm.target from h)]
    exact ⟨le_rfl,zero_le_one⟩
  · exact (support_move (e:=e.symm) v.hasCompactSupport hv).trans
      (image_subset_iff.mpr (hn.trans inter_subset_right))
  · rintro y (rfl : y = x)
    exact (move_eq (u:=⇑v) (e:=e.symm) he).trans
      (v.eventuallyEq_one.comp_tendsto (e.continuousAt he))

end Surface

end ANNS.ChapterIII.Uniformization
