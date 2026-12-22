module

public import ANNS.ChapterIII.KazamaAtlas

/-! # ANNS III.2.199. The two and only two overlap components -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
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
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
variable (c : Circular U)

def joint (A : Windows a) (U : Opens ℂ) : Cell a :=
  ⟨patch U A.m A.M ∪ patch U A.l A.h,(patch_open U _ _).union (patch_open U _ _),
    A.l,A.pos,by
      rintro x (h|h)
      · exact ⟨A.lm.trans h.1.1,h.1.2.trans A.width⟩
      exact ⟨h.1.1,h.1.2.trans (A.below.trans A.width)⟩⟩

theorem split_disjoint (U : Opens ℂ) : Disjoint (patch U A.m A.M) (patch U A.l A.h) :=
  Set.disjoint_left.mpr fun _ hx hy => (A.gap.trans hx.1.1).not_ge hy.1.2.le

abbrev firstRegion (U : Opens ℂ) := region A hu (firstCell A U)
abbrev secondRegion (U : Opens ℂ) := region A hu (secondCell A U)
abbrev intersection (U : Opens ℂ) := firstRegion A hu U ⊓ secondRegion A hu U
abbrev domain (U : Opens ℂ) := firstRegion A hu U ⊔ secondRegion A hu U

include hu in
theorem iter_unit (n : ℤ) : ‖u^n‖ = 1 := by rw [norm_zpow,hu,one_zpow]

include hu c in
theorem iter_fibre (n : ℤ) (hx : x.2 ∈ U) : (iterate a u n x).2 ∈ U :=
  c (iter_unit hu n) _ hx

theorem domain_mono (h : V ≤ U) : domain A hu V ≤ domain A hu U := by
  rintro v (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
  · exact Or.inl ⟨x,⟨hx.1,h hx.2⟩,rfl⟩
  exact Or.inr ⟨x,⟨hx.1,h hx.2⟩,rfl⟩

include c in
theorem domain_iff (hx : x ∈ upstairs) : π A hu x ∈ domain A hu U ↔ x.2 ∈ U := by
  constructor
  · rintro (⟨y,hy,e⟩|⟨y,hy,e⟩)
    · obtain ⟨n,rfl⟩ := (π_fibres A hu ((firstCell A U).sub hy) hx).mp e
      exact iter_fibre hu c n hy.2
    obtain ⟨n,rfl⟩ := (π_fibres A hu ((secondCell A U).sub hy) hx).mp e
    exact iter_fibre hu c n hy.2
  intro h
  obtain ⟨y,i,j,k⟩ := representative A hu (π A hu x)
  have hy : y ∈ upstairs := norm_pos_iff.mp (A.hpos.trans_le i)
  obtain ⟨n,b⟩ := (π_fibres A hu hx hy).mp k.symm
  have d : y.2 ∈ U := b ▸ iter_fibre hu c n h
  by_cases l : ‖y.1‖ < A.M
  · exact Or.inl ⟨y,⟨⟨A.seam.trans_le i,l⟩,d⟩,k⟩
  exact Or.inr ⟨y,⟨⟨A.middle.trans_le (not_lt.mp l),j⟩,d⟩,k⟩

include c in
theorem quotient_region :
    (domain A hu U : Set (Total A hu)) = π A hu '' (upstairs ∩ Prod.snd ⁻¹' (U : Set ℂ)) := by
  ext v
  constructor
  · intro h
    obtain ⟨x,i,j,rfl⟩ := representative A hu v
    have hx : x ∈ upstairs := norm_pos_iff.mp (A.hpos.trans_le i)
    exact ⟨x,⟨hx,(domain_iff A hu c hx).mp h⟩,rfl⟩
  rintro ⟨x,⟨hx,j⟩,rfl⟩
  exact (domain_iff A hu c hx).mpr j

include hu in
theorem overlap_indices {n : ℤ} (hx : x.1 ∈ annulus A.l A.M)
    (hy : (iterate a u n x).1 ∈ annulus A.m A.top) : n = 0 ∨ n = 1 := by
  have l : 0 ≤ n := by
    by_contra! h
    exact ((hx.2.trans A.width).not_ge ((mul_le_mul_of_nonneg_left
      (A.lm.trans hy.1).le A.amp.le).trans (retreat A hu h x)))
  have j : n ≤ 1 := by
    by_contra! h
    have b := advance A (show 0 < n-1 by omega) x u
    have d := advance A (show (0:ℤ) < 1 by decide) (iterate a u (n-1) x) u
    rw [iter_comp A hu,show 1+(n-1) = n by omega] at d
    have k : A.h < ‖(iterate a u (n-1) x).1‖ :=
      ((A.below.trans A.width).trans (mul_lt_mul_of_pos_left hx.1 A.amp)).trans_le b
    exact hy.2.not_ge ((mul_le_mul_of_nonneg_left k.le A.amp.le).trans d)
  omega

include c in
theorem intersection_eq : intersection A hu U = region A hu (joint A U) := by
  ext v
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,e⟩⟩
    obtain ⟨n,rfl⟩ := (π_fibres A hu ((firstCell A U).sub hx)
      ((secondCell A U).sub hy)).mp e.symm
    refine ⟨x,?_,rfl⟩
    rcases overlap_indices A hu hx.1 hy.1 with rfl|rfl
    · rw [iter_zero] at hy
      exact Or.inl ⟨⟨hy.1.1,hx.1.2⟩,hx.2⟩
    rw [iter_one] at hy
    have j : ‖a*x.1‖ < ‖a‖*A.h := hy.1.2
    rw [norm_mul] at j
    exact Or.inr ⟨⟨hx.1.1,lt_of_mul_lt_mul_left j A.amp.le⟩,hx.2⟩
  rintro ⟨x,(hx|hx),rfl⟩
  · exact ⟨⟨x,⟨⟨A.lm.trans hx.1.1,hx.1.2⟩,hx.2⟩,rfl⟩,
      ⟨x,⟨⟨hx.1.1,hx.1.2.trans A.max_lt_top⟩,hx.2⟩,rfl⟩⟩
  refine ⟨⟨x,⟨⟨hx.1.1,hx.1.2.trans A.below⟩,hx.2⟩,rfl⟩,
    ⟨twist a u x,⟨A.shift_seam hx.1,c hu _ hx.2⟩,?_⟩⟩
  simpa only [iter_one] using π_iter A hu 1 (from_annulus A.pos hx.1)

end ANNS.ChapterIII.Kazama.Suspension
