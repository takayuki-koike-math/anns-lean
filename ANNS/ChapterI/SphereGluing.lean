module

public import ANNS.ChapterI.SphereCharts

/-! # Exercise I.6. Gluing on the sphere identifies the kernel -/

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

def globalSpace (k : Kind) : Submodule ℂ (P → ℂ) where
  carrier := {f | (∀ z, Regular k (f ∘ zChart) z) ∧ (∀ w, Regular k (f ∘ wChart) w)}
  zero_mem' := ⟨fun z ↦ constant_regular k 0 z,fun w ↦ constant_regular k 0 w⟩
  add_mem' := fun h g ↦ ⟨fun z ↦ (h.1 z).add (g.1 z),fun w ↦ (h.2 w).add (g.2 w)⟩
  smul_mem' := fun c _ h ↦ ⟨fun z ↦ (h.1 z).smul c,fun w ↦ (h.2 w).smul c⟩

theorem from_discs (hr : 0<r) (h : r<R) {F : P → ℂ}
    (hf : ∀ z ∈ ball (0:ℂ) R, Regular k (F ∘ zChart) z)
    (hg : ∀ w ∈ ball (0:ℂ) r⁻¹, Regular k (F ∘ wChart) w) : F ∈ globalSpace k := by
  constructor
  · intro z
    by_cases hz : ‖z‖<R
    · exact hf _ (by rwa [mem_ball,dist_zero_right])
    have hu := h.trans_le (le_of_not_gt hz)
    have hn := norm_pos_iff.mp (hr.trans hu)
    apply ((hg _ (inv_mem_disc hr hu)).invArg hn).congr
    filter_upwards [isOpen_ne.mem_nhds hn] with w hw
    simp [overlap (show w≠0 from hw)]
  · intro w
    by_cases hw : ‖w‖<r⁻¹
    · exact hg _ (by rwa [mem_ball,dist_zero_right])
    have hw' := (inv_pos.mpr hr).trans_le (le_of_not_gt hw)
    have hn := norm_pos_iff.mp hw'
    have hu := ((inv_lt_inv₀ (hr.trans h) hr).mpr h).trans_le (le_of_not_gt hw)
    have hv : w⁻¹ ∈ ball (0:ℂ) R := by
      rw [mem_ball,dist_zero_right,norm_inv]
      exact (inv_lt_comm₀ hw' (hr.trans h)).mpr hu
    apply ((hf _ hv).invArg hn).congr
    filter_upwards [isOpen_ne.mem_nhds hn] with z hz
    simp [wChart,show z≠0 from hz]

def restriction (k : Kind) (r R : ℝ) : globalSpace k →ₗ[ℂ] Pair k r R where
  toFun F := (sec (F.val ∘ zChart) (fun z _ ↦ F.property.1 z),
    sec (F.val ∘ wChart) (fun w _ ↦ F.property.2 w))
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

theorem restriction_injective (k : Kind) (hr : 0<r) (h : r<R) :
    Injective (restriction k r R) := by
  intro F G he
  apply Subtype.ext
  funext p
  have hp : p ∈ zChart '' ball 0 R ∪ wChart '' ball 0 r⁻¹ := by rw [sphere_cover hr h];trivial
  rcases hp with ⟨z,hz,rfl⟩|⟨w,hw,rfl⟩
  · exact congrArg (fun u : Pair k r R ↦ u.1.val ⟨z,hz⟩) he
  · exact congrArg (fun u : Pair k r R ↦ u.2.val ⟨w,hw⟩) he

def glue (R : ℝ) (f g : ℂ → ℂ) : P → ℂ :=
  OnePoint.rec (g 0) (fun z ↦ if ‖z‖<R then f z else g z⁻¹)

theorem glue_z (R : ℝ) (f g : ℂ → ℂ) : EqOn (glue R f g ∘ zChart) f (ball 0 R) := by
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  exact ite_eq_left hz

theorem glue_w (hr : 0<r) {f g : ℂ → ℂ} (he : ∀ z ∈ annulus r R, f z=g z⁻¹) :
    EqOn (glue R f g ∘ wChart) g (ball 0 r⁻¹) := by
  intro w hw
  by_cases hn : w=0
  · rw [hn,comp_apply,w_zero];rfl
  rw [comp_apply,wChart,ite_eq_right hn]
  change (if ‖w⁻¹‖<R then f w⁻¹ else g w⁻¹⁻¹)=_
  split_ifs with hm
  · rw [he _ ⟨inv_mem_exterior hr hw hn,hm⟩,inv_inv]
  · rw [inv_inv]

theorem range_restriction (k : Kind) (hr : 0<r) (h : r<R) :
    LinearMap.range (restriction k r R)=LinearMap.ker (delta k hr R) := by
  ext u
  rw [mem_ker]
  constructor
  · rintro ⟨F,rfl⟩ z
    change F.val (zChart z)=F.val (wChart (z:ℂ)⁻¹)
    rw [overlap (norm_pos_iff.mp (hr.trans z.property.1))]
  intro hu
  obtain ⟨f,hf,ef⟩ := u.1.property
  obtain ⟨g,hg,eg⟩ := u.2.property
  have he : ∀ z ∈ annulus r R, f z=g z⁻¹ := fun z hz ↦
    (ef _).symm.trans ((hu ⟨z,hz⟩).trans (eg _))
  have he₀ := glue_z R f g
  have he₁ := glue_w hr he
  have hF : glue R f g ∈ globalSpace k := by
    apply from_discs hr h
    · exact fun z hz ↦ (hf z hz).congr (he₀.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))
    · exact fun w hw ↦ (hg w hw).congr (he₁.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw))
  refine ⟨⟨_,hF⟩,Prod.ext (Subtype.ext (funext fun z ↦ ?_)) (Subtype.ext (funext fun w ↦ ?_))⟩
  · exact (he₀ z.property).trans (ef z).symm
  · exact (he₁ w.property).trans (eg w).symm

def kernelEquiv (k : Kind) (hr : 0<r) (h : r<R) :
    globalSpace k ≃ₗ[ℂ] LinearMap.ker (delta k hr R) :=
  (LinearEquiv.ofInjective (restriction k r R) (restriction_injective k hr h)).trans
    (LinearEquiv.ofEq _ _ (range_restriction k hr h))

end ANNS.SphereDifference
