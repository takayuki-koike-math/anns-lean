module

public import ANNS.ChapterIII.UniformDirControlUnion

/-! # ANNS III.2.176. A common mean for every compact set on a connected surface. -/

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

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
variable {c d : (X → ℝ) → ℝ} {K L : Set X}


namespace Controlled

variable [T2Space X]

/-- A coordinate ball with a mean controlling the local oscillation. -/
theorem around (D : Surface A) (x : X) : ∃ (c : (X → ℝ) → ℝ) (K : Set X),
    K ∈ 𝓝 x ∧ IsCompact K ∧ D.Controlled K c := by
  let e := D.c x
  have hx := D.center x
  obtain ⟨r,hr,ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hx))
  have hj : closedBall (e x) (3*(r/3)) ⊆ e.target := by rwa [show 3*(r/3) = r by ring]
  have hi : closedBall (e x) (r/3) ⊆ e.target :=
    (closedBall_subset_closedBall (by linarith : r/3 ≤ r)).trans ht
  have hn := e.symm.image_mem_nhds (e.map_source hx)
    (closedBall_mem_nhds _ (by positivity : 0 < r/3))
  rw [e.left_inv hx] at hn
  exact ⟨_,_,hn,(isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono hi),FiniteEnergy.on_disk D x _ (by positivity) hj⟩

def good (D : Surface A) (c : (X → ℝ) → ℝ) : Set X :=
  {x | ∃ K ∈ 𝓝 x, IsCompact K ∧ D.Controlled K c}

theorem good_clopen (D : Surface A) (c : (X → ℝ) → ℝ) : IsClopen (good D c) := by
  constructor
  · apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨d,L,hl,hL,hd⟩ := around D x
    obtain ⟨y,⟨K,hk,hK,hc⟩,hy⟩ :=
      ((mem_closure_iff_frequently.mp hx).and_eventually (eventually_eventually_nhds.mpr hl)).exists
    have h : 0 < D.μ.real (K ∩ L) := ENNReal.toReal_pos
      (Measure.measure_pos_of_mem_nhds D.μ (inter_mem hk hy)).ne' (hK.inter hL).measure_lt_top.ne
    exact ⟨L,hl,hL,move_mean hK hL hc hd h⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨K,hk,hK,hc⟩
    exact (eventually_eventually_nhds.mpr hk).mono fun _ h => ⟨K,h,hK,hc⟩

/-- A center independent of the compact set. The Poincaré constant may depend on that set. -/
theorem poincare [ConnectedSpace X] (D : Surface A) :
    ∃ c,∀ K,IsCompact K → D.Controlled K c := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨c,K,hk,hK,hc⟩ := around D x
  have hg := (good_clopen D c).eq_univ ⟨x,K,hk,hK,hc⟩
  refine ⟨c,fun L hL => ?_⟩
  have hh : ∃ R,L ⊆ R ∧ IsCompact R ∧ D.Controlled R c := by
    apply hL.induction_on (p:=fun T => ∃ R,T ⊆ R ∧ IsCompact R ∧ D.Controlled R c)
    · exact ⟨K,empty_subset _,hK,hc⟩
    · rintro _ _ h ⟨_,hi,ha,hb⟩
      exact ⟨_,h.trans hi,ha,hb⟩
    · rintro _ _ ⟨R,hr,ha,hb⟩ ⟨T,ht,hd,he⟩
      exact ⟨R ∪ T,union_subset_union hr ht,ha.union hd,union ha hd hb he⟩
    intro y _
    obtain ⟨R,hr,ha,hb⟩ := show y ∈ good D c from hg.symm ▸ mem_univ y
    exact ⟨R,mem_nhdsWithin_of_mem_nhds hr,R,Subset.refl _,ha,hb⟩
  obtain ⟨R,he,hr,M,hm,h⟩ := hh
  exact ⟨M,hm,fun u hu => (monotone hu hr he _).trans (h u hu)⟩

end Controlled

end Surface

end ANNS.ChapterIII.Uniformization
