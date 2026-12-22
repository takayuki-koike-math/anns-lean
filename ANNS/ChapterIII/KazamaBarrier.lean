module

public import ANNS.ChapterIII.KazamaSuspension
public import ANNS.ChapterIII.GrauertBallCover
public import ANNS.ChapterIII.ComplexModels

/-! # ANNS III.2.199. Interior bounds for hulls using reciprocal coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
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
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry

theorem bounded_coordinate {X : Type} [TopologicalSpace X] {K S : Set X}
    {D : Set ℂ} (f : X → ℂ) (hf : Continuous f) (inside : ∀ x,f x ∈ D)
    (k : IsCompact K)
    (b : ∀ r, (∀ x ∈ K,‖f x‖ ≤ r) → ∀ x ∈ S,‖f x‖ ≤ r)
    (j : ∀ z ∉ D, ∀ r, (∀ x ∈ K,‖(f x-z)⁻¹‖ ≤ r) → ∀ x ∈ S,‖(f x-z)⁻¹‖ ≤ r) :
    IsCompact (closure (f '' S)) ∧ closure (f '' S) ⊆ D := by
  constructor
  · obtain ⟨r,m⟩ := k.exists_bound_of_continuousOn hf.continuousOn
    exact (isCompact_closedBall (0:ℂ) r).closure_of_subset (by
      rintro _ ⟨x,hx,rfl⟩
      exact mem_closedBall_zero_iff.mpr (b r m x hx))
  intro z hz
  by_contra t
  have n (x : X) : f x - z ≠ 0 := sub_ne_zero.mpr fun e => t (e ▸ inside x)
  obtain ⟨r,m⟩ := k.exists_bound_of_continuousOn
    ((hf.sub (continuous_const (y:=z))).inv₀ n).continuousOn
  have d : 0 < max 1 r := zero_lt_one.trans_le (le_max_left _ _)
  have e : f '' S ⊆ {y | (max 1 r)⁻¹ ≤ ‖y-z‖} := by
    rintro _ ⟨x,hx,rfl⟩
    have v := (j z t r m x hx).trans (le_max_right 1 r)
    rw [norm_inv] at v
    exact (inv_le_comm₀ d (norm_pos_iff.mpr (n x))).mpr v
  have u : (max 1 r)⁻¹ ≤ ‖z-z‖ := closure_minimal e
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm) hz
  rw [sub_self,norm_zero] at u
  exact (inv_pos.mpr d).not_ge u

theorem complexSpace : IsComplexSpace (atlas A hu).object := example_2_31_i (manifold A hu)

theorem hull_isClosed {R : LocRingSpC} (h : IsComplexSpace R) (K : Set R.space) :
    IsClosed (HolomorphicHull R K) := by
  have e : HolomorphicHull R K =
      ⋂ s : Sections R.space ⊤, ⋂ r : ℝ,
        ⋂ (_ : ∀ x ∈ K, ‖R.value (U:=⊤) ⟨x,trivial⟩ s‖ ≤ r),
          {x : R.space | ‖R.value (U:=⊤) ⟨x,trivial⟩ s‖ ≤ r} := by
    ext x
    simp only [HolomorphicHull,mem_ofPred_eq,mem_iInter]
  rw [e]
  refine isClosed_iInter fun s => isClosed_iInter fun r => isClosed_iInter fun _ => ?_
  simp_rw [← reduction_value h]
  exact isClosed_le ((ThickModel.functions h).continuous _).norm continuous_const

theorem globalize {R : LocRingSpC} {W : Opens R.space} (s : Sections R.space W) :
    ∃ b : Sections (R.restrict W).space ⊤, ∀ x : W,
      (R.restrict W).value (U:=⊤) ⟨x,trivial⟩ b = R.value x s := by
  let i := LocRingSpC.inclusion R W
  let B := (Opens.map i.val.base).obj W
  have e : ⊤ ≤ B := fun x _ => x.property
  let g := i.val.c.app (op W) s
  refine ⟨(R.restrict W).space.presheaf.map (homOfLE e).op g,fun x => ?_⟩
  exact ((R.restrict W).value_res e g ⟨x,trivial⟩).trans
    (LocRingSpC.remark_3_95 i (V:=W) ⟨x,x.property⟩ s)

end ANNS.ChapterIII.Kazama.Suspension

