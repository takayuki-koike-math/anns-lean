module

public import ANNS.ChapterI.OpenContractionCohomology
public import ANNS.ChapterI.OpenDeRhamZeroHomotopy
public import ANNS.ChapterI.CompactCylinderIntegral

/-! # I.8.46: ordinary de Rham cohomology of an open cylinder

Projection and the central slice induce inverse maps on the actual
open-domain de Rham quotients, including degree zero. The affine retraction
is constructed on an open neighborhood of the entire time cylinder.
Functoriality of actual derivative pullback is proved and exported as well.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace
open scoped ContDiff Topology

namespace ANNS.OpenEuclideanForms

variable {E V W F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : Opens E) (U' : Opens V) (U'' : Opens W)
    (f : E → V) (hf : ContDiffOn ℝ ∞ f U) (hm : MapsTo f U U')
    (g : V → W) (hg : ContDiffOn ℝ ∞ g U') (hn : MapsTo g U' U'') {p : ℕ}

theorem pullback_comp (η : Space (F := F) U'' p) :
    pullback U U' f hf hm (pullback U' U'' g hg hn η)=
      pullback U U'' (g ∘ f) (hg.comp hf hm) (hn.comp hm) η := by
  apply ext_of_eqOn U
  intro x hx
  rw [pullback_apply U U' f hf hm _ hx,pullback_apply U U'' _ _ _ _ hx]
  unfold FormPullback.pullback
  rw [pullback_apply U' U'' g hg hn η (hm hx)]
  unfold FormPullback.pullback
  rw [fderiv_comp x ((hg.contDiffAt (U'.isOpen.mem_nhds (hm hx))).differentiableAt (by simp))
    ((hf.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp))]
  rfl

local instance : AddCommGroup (d (F := F) (p := p) U).ker := (d (F := F) (p := p) U).ker.addCommGroup
local instance : Module ℂ (d (F := F) (p := p) U).ker := (d (F := F) (p := p) U).ker.module
local instance : AddCommGroup (d (F := F) (p := p) U').ker := (d (F := F) (p := p) U').ker.addCommGroup
local instance : Module ℂ (d (F := F) (p := p) U').ker := (d (F := F) (p := p) U').ker.module
local instance : AddCommGroup (d (F := F) (p := p) U'').ker := (d (F := F) (p := p) U'').ker.addCommGroup
local instance : Module ℂ (d (F := F) (p := p) U'').ker := (d (F := F) (p := p) U'').ker.module

theorem pullbackCycles_comp (η : (d (F := F) (p := p) U'').ker) :
    pullbackCycles U U' f hf hm (pullbackCycles U' U'' g hg hn η)=
      pullbackCycles U U'' (g ∘ f) (hg.comp hf hm) (hn.comp hm) η :=
  Subtype.ext (pullback_comp U U' U'' f hf hm g hg hn η.val)

theorem cohomologyPullback_comp (q : PositiveCohomology (F := F) U'' p) :
    cohomologyPullback U U' f hf hm (cohomologyPullback U' U'' g hg hn q)=
      cohomologyPullback U U'' (g ∘ f) (hg.comp hf hm) (hn.comp hm) q := by
  obtain ⟨η,rfl⟩ := (boundary (F := F) (p := p) U'').range.mkQ_surjective q
  exact congrArg Submodule.Quotient.mk (pullbackCycles_comp U U' U'' f hf hm g hg hn η)

end ANNS.OpenEuclideanForms

namespace ANNS.OpenEuclideanForms
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : Opens E) {p : ℕ}
local instance : AddCommGroup (d (F := F) (p := p) U).ker := (d (F := F) (p := p) U).ker.addCommGroup
local instance : Module ℂ (d (F := F) (p := p) U).ker := (d (F := F) (p := p) U).ker.module

theorem pullbackCycles_id (η : (d (F := F) (p := p) U).ker) :
    pullbackCycles U U id contDiffOn_id (fun _ hx ↦ hx) η=η :=
  Subtype.ext (pullback_id η.val)

theorem cohomologyPullback_id (q : PositiveCohomology (F := F) U p) :
    cohomologyPullback U U id contDiffOn_id (fun _ hx ↦ hx) q=q := by
  obtain ⟨η,rfl⟩ := (boundary (F := F) (p := p) U).range.mkQ_surjective q
  exact congrArg Submodule.Quotient.mk (pullbackCycles_id U η)

end ANNS.OpenEuclideanForms

namespace ANNS.OrdinaryCylinder
open OpenEuclideanForms CompactCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Opens E)

def retractMap (z : ℝ × (ℝ × E)) : ℝ × E := ((1-z.1)*z.2.1+z.1/2,z.2.2)

theorem retractMap_smooth : ContDiff ℝ ∞ (retractMap (E := E)) := by
  exact (((contDiff_const.sub contDiff_fst).mul contDiff_snd.fst).add
    (contDiff_fst.div_const 2)).prodMk contDiff_snd.snd

def retractHomotopy : OpenHomotopy (cylinder U) (cylinder U) where
  domain := ⟨retractMap ⁻¹' (cylinder U : Set (ℝ × E)),
    (cylinder U).isOpen.preimage retractMap_smooth.continuous⟩
  map := retractMap
  smooth := retractMap_smooth.contDiffOn
  mapsTo := fun _ hz ↦ hz
  cylinder := by
    rintro ⟨t,s,x⟩ ⟨ht,hs,hx⟩
    change t ∈ uIcc (0 : ℝ) 1 at ht
    change 0 < s ∧ s < 1 at hs
    have ht' : 0 ≤ t ∧ t ≤ 1 := by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1),mem_Icc] using ht
    change ((1-t)*s+t/2,x) ∈ Ioo 0 1 ×ˢ (U : Set E)
    refine ⟨?_,hx⟩
    change 0 < (1-t)*s+t/2 ∧ (1-t)*s+t/2 < 1
    have hmul := mul_nonneg (sub_nonneg.mpr ht'.2) (le_of_lt hs.1)
    have hmul' := mul_nonneg (sub_nonneg.mpr ht'.2) (le_of_lt (sub_pos.mpr hs.2))
    constructor
    · by_cases ht0 : t=0
      · simpa [ht0] using hs.1
      · have htpos : 0 < t := lt_of_le_of_ne ht'.1 (Ne.symm ht0)
        nlinarith
    · by_cases ht0 : t=0
      · simpa [ht0] using hs.2
      · have htpos : 0 < t := lt_of_le_of_ne ht'.1 (Ne.symm ht0)
        nlinarith

omit [NormedSpace ℝ E] in
theorem half_maps : MapsTo (fun x : E ↦ ((1/2 : ℝ),x)) U (cylinder U) :=
  fun _ hx ↦ ⟨⟨by norm_num,by norm_num⟩,hx⟩

omit [NormedSpace ℝ E] in
theorem projection_maps : MapsTo (Prod.snd : ℝ × E → E) (cylinder U) U := fun _ hx ↦ hx.2

theorem retract_zero : (fun x : ℝ × E ↦ (retractHomotopy U).map (0,x))=id := by
  funext x
  change ((1-(0 : ℝ))*x.1+0/2,x.2)=x
  simp

theorem retract_one : (fun x : ℝ × E ↦ (retractHomotopy U).map (1,x))=
    (fun x : E ↦ ((1/2 : ℝ),x)) ∘ Prod.snd := by
  funext x
  change ((1-(1 : ℝ))*x.1+1/2,x.2)=((1/2 : ℝ),x.2)
  simp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] {p : ℕ}

def projectCohomology : PositiveCohomology (F := F) U p →ₗ[ℂ]
    PositiveCohomology (F := F) (cylinder U) p :=
  cohomologyPullback (cylinder U) U Prod.snd contDiffOn_snd (projection_maps U)

def sliceCohomology : PositiveCohomology (F := F) (cylinder U) p →ₗ[ℂ]
    PositiveCohomology (F := F) U p :=
  cohomologyPullback U (cylinder U) (fun x ↦ ((1/2 : ℝ),x))
    (contDiffOn_const.prodMk contDiffOn_id) (half_maps U)

omit [CompleteSpace F] in
theorem slice_project (q : PositiveCohomology (F := F) U p) :
    sliceCohomology U (projectCohomology U q)=q := by
  change cohomologyPullback _ _ _ _ _ (cohomologyPullback _ _ _ _ _ q)=q
  rw [cohomologyPullback_comp]
  exact cohomologyPullback_id U q

theorem project_slice (q : PositiveCohomology (F := F) (cylinder U) p) :
    projectCohomology U (sliceCohomology U q)=q := by
  change cohomologyPullback _ _ _ _ _ (cohomologyPullback _ _ _ _ _ q)=q
  rw [cohomologyPullback_comp]
  have h := congrArg (fun L ↦ L q) ((retractHomotopy U).cohomologyPullback_eq (F := F) (p := p))
  simp only [retract_one,retract_zero] at h
  exact h.trans (cohomologyPullback_id (cylinder U) q)

def positiveEquiv : PositiveCohomology (F := F) U p ≃ₗ[ℂ]
    PositiveCohomology (F := F) (cylinder U) p :=
  LinearEquiv.ofLinearMap (projectCohomology U) (sliceCohomology U)
    (LinearMap.ext (project_slice U)) (LinearMap.ext (slice_project U))

local instance : AddCommGroup (ZeroCohomology (F := F) U) := (d (F := F) (p := 0) U).ker.addCommGroup
local instance : Module ℂ (ZeroCohomology (F := F) U) := (d (F := F) (p := 0) U).ker.module
local instance : AddCommGroup (ZeroCohomology (F := F) (cylinder U)) := (d (F := F) (p := 0) (cylinder U)).ker.addCommGroup
local instance : Module ℂ (ZeroCohomology (F := F) (cylinder U)) := (d (F := F) (p := 0) (cylinder U)).ker.module

def projectZero : ZeroCohomology (F := F) U →ₗ[ℂ] ZeroCohomology (F := F) (cylinder U) :=
  pullbackCycles (cylinder U) U Prod.snd contDiffOn_snd (projection_maps U)

def sliceZero : ZeroCohomology (F := F) (cylinder U) →ₗ[ℂ] ZeroCohomology (F := F) U :=
  pullbackCycles U (cylinder U) (fun x ↦ ((1/2 : ℝ),x))
    (contDiffOn_const.prodMk contDiffOn_id) (half_maps U)

omit [CompleteSpace F] in
theorem slice_project_zero (q : ZeroCohomology (F := F) U) :
    sliceZero U (projectZero U q)=q := by
  change pullbackCycles _ _ _ _ _ (pullbackCycles _ _ _ _ _ q)=q
  rw [pullbackCycles_comp]
  exact pullbackCycles_id U q

theorem project_slice_zero (q : ZeroCohomology (F := F) (cylinder U)) :
    projectZero U (sliceZero U q)=q := by
  change pullbackCycles _ _ _ _ _ (pullbackCycles _ _ _ _ _ q)=q
  rw [pullbackCycles_comp]
  have h := congrArg (fun L ↦ L q) ((retractHomotopy U).zeroCohomologyPullback_eq (F := F))
  simp only [retract_one,retract_zero] at h
  exact h.trans (pullbackCycles_id (cylinder U) q)

def zeroEquiv : ZeroCohomology (F := F) U ≃ₗ[ℂ] ZeroCohomology (F := F) (cylinder U) :=
  LinearEquiv.ofLinearMap (projectZero U) (sliceZero U)
    (LinearMap.ext (project_slice_zero U)) (LinearMap.ext (slice_project_zero U))

end ANNS.OrdinaryCylinder
