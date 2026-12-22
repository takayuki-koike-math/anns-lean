module

public import ANNS.ChapterIII.KazamaCurveAtlas

/-! # ANNS III.2.198. The two base annuli, their intersection, and the inverse-image cover -/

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

theorem bothOpen_eq : bothOpen A = area A (commonSlice A) := by
  ext v
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,⟨w,hw,e⟩⟩
    obtain ⟨n,rfl⟩ := (q_fibres A ((leftSlice A).nz hz) ((rightSlice A).nz hw)).mp e.symm
    refine ⟨z,?_,rfl⟩
    rcases overlap_indices A unit_norm (x:=(z,0)) (n:=n) hz hw with rfl|rfl
    · rw [zpow_zero,one_mul] at hw
      exact Or.inl ⟨hw.1,hz.2⟩
    rw [zpow_one] at hw
    have j : ‖a*z‖ < ‖a‖*A.h := hw.2
    rw [norm_mul] at j
    exact Or.inr ⟨hz.1,lt_of_mul_lt_mul_left j A.amp.le⟩
  rintro ⟨z,(hz|hz),rfl⟩
  · exact ⟨⟨z,⟨A.lm.trans hz.1,hz.2⟩,rfl⟩,⟨z,⟨hz.1,hz.2.trans A.max_lt_top⟩,rfl⟩⟩
  refine ⟨⟨z,⟨hz.1,hz.2.trans A.below⟩,rfl⟩,⟨a*z,A.shift_seam hz,?_⟩⟩
  simpa only [zpow_one] using q_iter A 1 (z:=z) (norm_pos_iff.mp (A.pos.trans hz.1))

def slab (S : Slice a) (U : Opens ℂ) : Cell a :=
  ⟨S.D ×ˢ (U : Set ℂ),S.op.prod U.isOpen,by
    obtain ⟨r,p,h⟩ := S.small
    exact ⟨r,p,fun _ hx => h hx.1⟩⟩

variable (hu : ‖u‖ = 1)

theorem projection_slab (S : Slice a) (U : Opens ℂ) :
    MapsTo (projection A hu) (region A hu (slab S U)) (area A S) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x.1,hx.1,(projection_apply A hu ((slab S U).sub hx)).symm⟩

theorem projection_left (U : Opens ℂ) :
    MapsTo (projection A hu) (firstRegion A hu U) (leftOpen A) :=
  projection_slab A hu (leftSlice A) U

theorem projection_right (U : Opens ℂ) :
    MapsTo (projection A hu) (secondRegion A hu U) (rightOpen A) :=
  projection_slab A hu (rightSlice A) U

theorem projection_both (U : Opens ℂ) :
    MapsTo (projection A hu) (intersection A hu U) (bothOpen A) :=
  fun _ h => ⟨projection_left A hu U h.1,projection_right A hu U h.2⟩

theorem projection_full (U : Opens ℂ) :
    MapsTo (projection A hu) (domain A hu U) (fullOpen A) :=
  fun _ h => h.imp (fun t => projection_left A hu U t) (fun t => projection_right A hu U t)

theorem region_iff (S : Slice a) (c : Circular U) (v : Total A hu) :
    v ∈ region A hu (slab S U) ↔ v ∈ domain A hu U ∧ projection A hu v ∈ area A S := by
  constructor
  · intro h
    refine ⟨?_,projection_slab A hu S U h⟩
    obtain ⟨x,hx,rfl⟩ := h
    exact (domain_iff A hu c ((slab S U).sub hx)).mpr hx.2
  rintro ⟨h,k⟩
  obtain ⟨x,i,_,rfl⟩ := representative A hu v
  have p : x ∈ upstairs := norm_pos_iff.mp (A.hpos.trans_le i)
  rw [projection_apply A hu p] at k
  obtain ⟨z,hz,e⟩ := k
  obtain ⟨n,rfl⟩ := (q_fibres A (z:=x.1) p (S.nz hz)).mp e.symm
  exact ⟨iterate a u n x,⟨hz,iter_fibre hu c n ((domain_iff A hu c p).mp h)⟩,π_iter A hu n p⟩

end ANNS.ChapterIII.Kazama.Suspension.BaseCurve
