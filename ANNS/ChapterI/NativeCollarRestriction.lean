module

public import ANNS.ChapterI.NativeRestrictionContractible
public import ANNS.ChapterI.CollarSlices

/-! # A product end may be shortened for arbitrary flat coefficients

No global frame on the cross section or the collar is needed. Both interval
factors can be any contractible spaces in the indicated slice relation. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))



local instance collarRestrSpaceAdd (W : Opens M) : ∀ p,AddCommGroup (Open.Space A W p) := fun _ ↦ inferInstance
local instance collarRestrSpaceModule (W : Opens M) : ∀ p,Module ℂ (Open.Space A W p) := fun _ ↦ inferInstance
local instance collarRestrCycleAdd (W : Opens M) (p : ℕ) :
    AddCommGroup (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).addCommGroup
local instance collarRestrCycleModule (W : Opens M) (p : ℕ) :
    Module ℂ (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).module
local instance collarRestrAdd (W : Opens M) (p : ℕ) : AddCommGroup (Cohomology c hc A W p) :=
  Submodule.Quotient.addCommGroup _
local instance collarRestrModule (W : Opens M) (p : ℕ) : Module ℂ (Cohomology c hc A W p) :=
  Submodule.Quotient.module _

open Collar NativeCechForms

variable [T2Space M] [SigmaCompactSpace M]
    {Y T : Type*} [TopologicalSpace Y] [TopologicalSpace T] {D : Opens M} (e : D ≃ₜ Y × T)
    (B : Opens M) (S : Set T) (h : ∀ x : D, x.val ∈ B ↔ (e x).2 ∈ S)

theorem cylinder_restriction_descent {κ : Type*} (V : κ → Opens Y)
    (hV : ∀ p (t : Fin (p+1) → κ), RestrictionIso c hc A B (cylinder e (intersection V t))) :
    RestrictionIso c hc A B (cylinder e (ambient V)) := by
  rw [← cylinder_ambient]
  apply restrictionIso_of_intersections c hc A B
  intro p t
  rw [cylinder_intersection]
  exact hV p t

variable [ContractibleSpace T] [ContractibleSpace S]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

include h in
theorem cylinder_restriction_chart (χ : OpenPartialHomeomorph Y F) (V : Opens Y)
    (hV : (V : Set Y) ⊆ χ.source) : RestrictionIso c hc A B (cylinder e V) := by
  let W := OpenChartDomains.image χ V
  have hcov : ambient (OpenBallCover.cover W)=W := by
    apply le_antisymm
    · exact iSup_le fun i ↦ OpenBallCover.cover_subset W i
    · exact fun x hx ↦ Opens.mem_iSup.mpr (OpenBallCover.covers W x hx)
  let U := fun i ↦ OpenChartDomains.preimage χ (OpenBallCover.cover W i)
  have he : ambient U=V := by
    unfold U
    rw [OpenChartDomains.preimage_ambient,hcov,OpenChartDomains.preimage_image χ V hV]
  rw [← he]
  apply cylinder_restriction_descent
  intro p t
  let Z := intersection (OpenBallCover.cover W) t
  have ht : intersection U t=OpenChartDomains.preimage χ Z :=
    OpenChartDomains.preimage_intersection χ _ p t
  rw [ht]
  by_cases hz : (Z : Set F).Nonempty
  · let := (OpenBallCover.intersection_convex W p t).contractibleSpace hz
    have hzt : (Z : Set F) ⊆ χ.target := fun _ hy ↦ (OpenBallCover.cover_subset W (t 0) (hy 0)).1
    let := OpenChartDomains.preimage_contractible χ Z hzt
    let := (cylinderEquiv e (OpenChartDomains.preimage χ Z)).contractibleSpace
    let := (cylinderSliceEquiv e B S h (OpenChartDomains.preimage χ Z)).contractibleSpace
    exact cohomologyRestriction_contractible c hc A _ _ inf_le_left
  · have hb : Z=⊥ := SetLike.ext' (Set.not_nonempty_iff_eq_empty.mp hz)
    rw [hb,OpenChartDomains.preimage_bot,cylinder_bot]
    exact restrictionIso_of_le c hc A B ⊥ bot_le

include h in
theorem collar_restriction (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y] :
    RestrictionIso c hc A B D := by
  let U : Y → Opens Y := fun y ↦ ⟨(chartAt F y).source,(chartAt F y).open_source⟩
  have hU : ambient U=⊤ := top_unique fun y _ ↦ Opens.mem_iSup.mpr ⟨y,mem_chart_source F y⟩
  have H := cylinder_restriction_descent c hc A e B U
    (fun _ t ↦ cylinder_restriction_chart c hc A e B S h (chartAt F (t 0)) (intersection U t)
      (fun _ hx ↦ hx 0))
  rw [hU,cylinder_top] at H
  exact H

theorem restrictionIso_of_union (hD : RestrictionIso c hc A B D) (hcov : D ⊔ B=⊤) :
    RestrictionIso c hc A B ⊤ := by
  let U : Bool → Opens M := fun i ↦ if i then B else D
  have hU : ambient U=⊤ := by
    apply top_unique
    rw [← hcov]
    exact sup_le (le_iSup U false) (le_iSup U true)
  rw [← hU]
  apply restrictionIso_of_intersections
  intro p t
  by_cases ht : ∃ i, t i=true
  · obtain ⟨i,hi⟩ := ht
    apply restrictionIso_of_le
    intro x hx
    have hh : x ∈ U (t i) := hx i
    rw [hi] at hh
    exact hh
  · have ht' : ∀ i, t i=false := fun i ↦ Bool.eq_false_iff.mpr (fun hi ↦ ht ⟨i,hi⟩)
    have he : intersection U t=D := by
      apply le_antisymm
      · intro x hx
        have hh : x ∈ U (t 0) := hx 0
        rw [ht'] at hh
        exact hh
      · intro x hx i
        rw [ht']
        exact hx
    rw [he]
    exact hD

end ANNS.NativeOpenFlat
