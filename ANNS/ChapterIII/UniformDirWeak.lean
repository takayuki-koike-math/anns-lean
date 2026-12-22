module

public import ANNS.ChapterIII.UniformDirRead
public import ANNS.ChapterIII.DirichletWeyl

/-! # ANNS III.2.176. Testing a square-integrable differential on a scalar chart. -/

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

theorem pull_grad [T2Space X] {φ : ℂ → ℝ} (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (D.c i).target) (hz : z ∈ (D.c i).target) :
    D.grad (move (D.c i).symm φ) ((D.c i).symm z) =
      D.frame i ((D.c i).symm z) * Planar.grad φ z := by
  rw [grad_chart hz ((pull_test hd hk hs).smooth _)]
  congr 1
  apply Planar.grad_congr
  filter_upwards [(D.c i).open_target.mem_nhds hz] with y hy
  rw [comp_apply,move,indicator_of_mem (show (D.c i).symm y ∈ (D.c i).symm.target from (D.c i).map_target hy)]
  exact congrArg φ ((D.c i).right_inv hy)

theorem cancel_frame (ha : a ≠ 0) (h : r * ‖a‖ ^ 2 = 1) (b c : ℂ) :
    r • (b * conj (a*c)) = b / a * conj c := by
  have e : (r:ℂ) * (conj a * a) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,h,
      Complex.ofReal_one]
  rw [Complex.real_smul,map_mul]
  apply mul_right_cancel₀ ha
  calc
    _ = ((r:ℂ) * (conj a * a)) * (b * conj c) := by ring
    _ = _ := by rw [e]; field_simp

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

def Weak (D : Surface A) (W : X → ℂ) (S : Set X) : Prop :=
  ∀ v : X → ℝ,D.Test v → tsupport v ⊆ S → (∫ x, W x * conj (D.grad v x) ∂D.μ) = 0

theorem weak_read [T2Space X] (hu : U ⊆ (D.c i).target) (hm : Measurable W)
    (hw : D.Weak W ((D.c i).symm '' U)) :
    Planar.Weak U (U.indicator (D.read i W)) := by
  intro φ hd hk hs
  let e := D.c i
  let v := move e.symm φ
  have hv : D.Test v := pull_test hd hk (hs.trans hu)
  have he : tsupport v ⊆ e.symm '' U :=
    (support_move (e:=e.symm) hk (hs.trans hu)).trans (image_mono hs)
  have h1 : Measurable (fun x => W x * conj (D.grad v x)) :=
    hm.mul (Complex.continuous_conj.measurable.comp (grad_measurable hv.smooth))
  rw [← hw v hv he]
  symm
  refine (chart_integral (D:=D) (i:=i) h1.aestronglyMeasurable ?_ ?_ ?_).2
  · intro x hx
    have hy : x ∉ tsupport v := fun h => hx ((e.symm.mapsTo.mono_left hu).image_subset (he h))
    simp [D.grad_out hy]
  · intro z hz
    simp [indicator_of_notMem (show z ∉ U from fun h => hz (hu h))]
  intro z hz
  rw [pull_grad hd hk (hs.trans hu) hz,cancel_frame (frame_ne (e.map_target hz)) (frame_chart hz)]
  by_cases h : z ∈ U
  · rw [indicator_of_mem h]; rfl
  have hf : φ =ᶠ[𝓝 z] fun _ => (0:ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp (fun hz' => h (hs hz'))
  simp [Planar.grad_congr hf,Planar.grad_const]

end Surface

end ANNS.ChapterIII.Uniformization
