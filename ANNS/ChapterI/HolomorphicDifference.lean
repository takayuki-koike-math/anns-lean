module

public import ANNS.ChapterI.SphereGluing
public import Mathlib.Analysis.Complex.Liouville

/-! # Exercise I.6. Liouville and Laurent splitting give the diagonal and zero cokernel -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

open Metric Complex
open ANNS.AnnularCauchy
open scoped ContDiff
namespace ANNS.SphereDifference

variable {k : Kind} {r R : ℝ}

theorem Regular.to_hol (hk : k≠.smooth) {f : ℂ → ℂ} {z : ℂ} (hf : Regular k f z) :
    DifferentiableAt ℂ f z := by
  cases k
  · exact hf
  · contradiction
  · exact (differentiableAt_const (f z)).congr_of_eventuallyEq hf

theorem sphere_liouville (hk : k≠.smooth) (F : globalSpace k) :
    ∃ c : ℂ, F.val=fun _ ↦ c := by
  have hd : Differentiable ℂ (F.val ∘ zChart) := fun z ↦ (F.property.1 z).to_hol hk
  have hc : Continuous F.val := by
    rw [continuous_iff_continuousAt]
    intro p
    induction p using OnePoint.rec with
    | infty =>
      rw [← w_zero,← open_w.continuousAt_iff]
      exact ((F.property.2 0).to_hol hk).continuousAt
    | coe z => exact open_z.continuousAt_iff.mp (hd z).continuousAt
  obtain ⟨c,hc'⟩ := hd.exists_const_forall_eq_of_bounded
    ((isCompact_range hc).isBounded.subset (range_comp_subset_range _ _))
  exact ⟨c,OnePoint.denseRange_coe.equalizer hc continuous_const (funext hc')⟩

theorem diagonal (hk : k≠.smooth) (hr : 0<r) (h : r<R) (u : Pair k r R) :
    u ∈ LinearMap.ker (delta k hr R) ↔
      ∃ c : ℂ, u=(const k (ball 0 R) c,const k (ball 0 r⁻¹) c) := by
  constructor
  · rw [← range_restriction k hr h]
    rintro ⟨F,rfl⟩
    obtain ⟨c,hc⟩ := sphere_liouville hk F
    refine ⟨c,Prod.ext (Subtype.ext (funext fun z ↦ ?_)) (Subtype.ext (funext fun w ↦ ?_))⟩
    · exact congrFun hc (zChart z)
    · exact congrFun hc (wChart w)
  · rintro ⟨c,rfl⟩
    exact diagonal_mem k hr R c

def diagonalEquiv (hk : k≠.smooth) (hr : 0<r) (h : r<R) :
    ℂ ≃ₗ[ℂ] LinearMap.ker (delta k hr R) :=
  LinearEquiv.ofBijective
    (show ℂ →ₗ[ℂ] LinearMap.ker (delta k hr R) from
      { toFun := fun c ↦ ⟨_,diagonal_mem k hr R c⟩
        map_add' := by intros;rfl
        map_smul' := by intros;rfl }) (by
      constructor
      · intro a b he
        exact congrArg (fun u : LinearMap.ker (delta k hr R) ↦
          u.val.1.val ⟨0,mem_ball_self (hr.trans h)⟩) he
      · intro v
        obtain ⟨c,hc⟩ := (diagonal hk hr h _).mp v.property
        exact ⟨c,Subtype.ext hc.symm⟩)

theorem hol_surjective (hr : 0<r) (h : r<R) : Surjective (delta .hol hr R) := by
  intro u
  obtain ⟨f,hf,ef⟩ := u.property
  have hd : DifferentiableOn ℂ f (annulus r R) :=
    fun z hz ↦ (show DifferentiableAt ℂ f z from hf z hz).differentiableWithinAt
  refine ⟨(sec (k:=.hol) (-AnnularCauchy.inner r R f) (fun _ hz ↦
      (inner_holomorphic hr h hd).neg.differentiableAt (isOpen_ball.mem_nhds hz)),
    sec (k:=.hol) (outer r R f) (fun _ hw ↦
      (outer_holomorphic hr h hd).differentiableAt (isOpen_ball.mem_nhds hw))),
    Subtype.ext (funext fun z ↦ ?_)⟩
  change - -AnnularCauchy.inner r R f z + outer r R f (z:ℂ)⁻¹=u.val z
  rw [neg_neg,AnnularCauchy.split hr h hd z.property,ef]

theorem hol_cokernel (hr : 0<r) (h : r<R) :
    Subsingleton (space .hol (annulus r R) ⧸ LinearMap.range (delta .hol hr R)) :=
  Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr (hol_surjective hr h))

end ANNS.SphereDifference
