module

public import ANNS.ChapterIII.KazamaBands

/-! # ANNS III.2.199. Continuous projection by integration on one circle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}

def circlePoint (j : ρ ∈ Ioo r R) (w : U) (x : sphere (0:ℂ) ρ) : patch U r R :=
  ⟨(x.val,w.val),by
    have e := mem_sphere_zero_iff_norm.mp x.property
    exact ⟨⟨j.1.trans_eq e.symm,e.trans_lt j.2⟩,w.property⟩⟩

def traceCircle (p : 0 < r) (j : ρ ∈ Ioo r R) (f : Band U r R) (w : U) :
    C(↥(sphere (0:ℂ) ρ),ℂ) where
  toFun x := (x.val-0)⁻¹ * readBand f (circlePoint j w x)
  continuous_toFun := by
    refine ((continuous_subtypeVal.sub continuous_const).inv₀ ?_).mul
      ((readBand f).continuous.comp ((continuous_subtypeVal.prodMk continuous_const).subtype_mk _))
    intro x
    change x.val-0 ≠ 0
    rw [sub_zero]
    exact norm_pos_iff.mp ((p.trans j.1).trans_eq (mem_sphere_zero_iff_norm.mp x.property).symm)

theorem trace_cont (p : 0 < r) (j : ρ ∈ Ioo r R) :
    Continuous (fun e : Band U r R × U => traceCircle p j e.1 e.2) := by
  let _ := (patch_open U r R).locallyCompactSpace
  apply ContinuousMap.continuous_of_continuous_uncurry
  refine (((continuous_subtypeVal.comp continuous_snd).sub continuous_const).inv₀ ?_).mul
    (continuous_eval.comp ((readBand.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
      (((continuous_subtypeVal.comp continuous_snd).prodMk
        (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst))).subtype_mk _)))
  intro e
  change e.2.val-0 ≠ 0
  rw [sub_zero]
  exact norm_pos_iff.mp ((p.trans j.1).trans_eq (mem_sphere_zero_iff_norm.mp e.2.property).symm)

def meanFn (p : 0 < r) (h : r < R) (f : Band U r R) : Space U :=
  element (average_hol (regular_rep f) p h)

theorem mean_integral (p : 0 < r) (h : r < R) (j : ρ ∈ Ioo r R)
    (f : Band U r R) (w : U) :
    values U (meanFn p h f) w = (2 * (Real.pi:ℂ) * Complex.I)⁻¹ *
      circleFunctional 0 ρ (p.trans j.1).le (traceCircle p j f w) := by
  change average r R (rep f) w.val = _
  rw [average_eq (regular_rep f) p h j w.property]
  unfold cauchy
  congr 1
  refine (circleFunctional_eq 0 ρ (p.trans j.1).le _ _ ?_).symm
  intro x hx
  exact congrArg ((x - 0)⁻¹ * ·) (read_eq f (circlePoint j w ⟨x,hx⟩))

theorem mean_cont (p : 0 < r) (h : r < R) : Continuous (meanFn (U:=U) p h) := by
  obtain ⟨ρ,i,k⟩ := exists_between h
  have j : ρ ∈ Ioo r R := ⟨i,k⟩
  change Continuous (fun f : Band U r R => (show Hol U from meanFn p h f))
  apply continuous_induced_rng.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_const.mul ((circleFunctional 0 ρ (p.trans i).le).continuous.comp
    (trace_cont (U:=U) p j))).congr (fun x => (mean_integral p h j x.1 x.2).symm)

def bandMean (p : 0 < r) (h : r < R) : Band U r R →L[ℂ] Space U where
  toFun := meanFn p h
  map_add' f g := by
    obtain ⟨ρ,i,k⟩ := exists_between h
    have j : ρ ∈ Ioo r R := ⟨i,k⟩
    apply values_ext
    intro w
    have e : traceCircle p j (f+g) w = traceCircle p j f w + traceCircle p j g w :=
      ContinuousMap.ext (fun x => mul_add _ _ _)
    rw [map_add,ContinuousMap.add_apply,mean_integral p h j,mean_integral p h j,
      mean_integral p h j,e,map_add,mul_add]
  map_smul' a f := by
    obtain ⟨ρ,i,k⟩ := exists_between h
    have j : ρ ∈ Ioo r R := ⟨i,k⟩
    apply values_ext
    intro w
    have e : traceCircle p j (a • f) w = a • traceCircle p j f w :=
      ContinuousMap.ext (fun x => mul_left_comm _ _ _)
    rw [map_smul,ContinuousMap.smul_apply,mean_integral p h j,mean_integral p h j,
      e,map_smul,RingHom.id_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
  cont := mean_cont p h

theorem mean_apply (p : 0 < r) (h : r < R) (f : Band U r R) (w : U) :
    values U (bandMean p h f) w = average r R (rep f) w.val := rfl

end ANNS.ChapterIII.Kazama.Suspension

