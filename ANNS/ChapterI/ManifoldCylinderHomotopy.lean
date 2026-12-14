module

public import ANNS.ChapterI.ManifoldDeformationRetract
public import ANNS.ChapterI.SmoothHomotopy

/-! # A genuine smooth deformation retraction of (0,1) times a manifold

The affine time contraction is constructed on an open neighborhood of the
full time cylinder. Its interval coordinate is the actual open-submanifold
coordinate, and both endpoint identities are proved.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Bundle TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ANNS.ManifoldCylinder

def interval : Opens ℝ := ⟨Ioo 0 1,isOpen_Ioo⟩
abbrev Interval : Type := interval
def middle : Interval := ⟨1/2,by constructor <;> norm_num⟩

def projection : ℝ → Interval := (SmoothHomotopy.exists_open_projection interval middle).choose

theorem projection_smooth : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ projection interval :=
  (SmoothHomotopy.exists_open_projection interval middle).choose_spec.1

theorem projection_apply (s : Interval) : projection s.val=s :=
  (SmoothHomotopy.exists_open_projection interval middle).choose_spec.2 s

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

abbrev Cylinder (M : Type*) := Interval × M

instance cylinderChartedSpace : ChartedSpace (ℝ × E) (Cylinder M) :=
  prodChartedSpace ℝ Interval E M

def affineTime (z : ℝ × Cylinder M) : ℝ := (1-z.1)*z.2.1.val+z.1/2

theorem affineTime_smooth : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ × E)) 𝓘(ℝ,ℝ) ∞
    (affineTime (M := M)) := by
  rw [modelWithCornersSelf_prod]
  exact ((contMDiff_const.sub contMDiff_fst).mul
    (contMDiff_subtypeVal.comp (contMDiff_fst.comp contMDiff_snd))).add
      (contMDiff_fst.div_const 2)

def retractMap (z : ℝ × Cylinder M) : Cylinder M := (projection (affineTime z),z.2.2)

def retractDomain : Opens (ℝ × Cylinder M) :=
  ⟨affineTime ⁻¹' (interval : Set ℝ),interval.isOpen.preimage
    (affineTime_smooth (E := E) (M := M)).continuous⟩

theorem retractMap_smooth : ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ × E)) 𝓘(ℝ,ℝ × E) ∞
    (retractMap (M := M)) (retractDomain (E := E) (M := M)) := by
  have ht : ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ × E)) 𝓘(ℝ,ℝ) ∞
      (fun z : ℝ × Cylinder M ↦ projection (affineTime z)) (retractDomain (E := E) (M := M)) :=
    projection_smooth.comp (affineTime_smooth (E := E) (M := M)).contMDiffOn (fun _ hz ↦ hz)
  rw [modelWithCornersSelf_prod] at ht ⊢
  exact ht.prodMk (contMDiff_snd.comp contMDiff_snd).contMDiffOn

theorem retractDomain_contains : uIcc (0 : ℝ) 1 ×ˢ (univ : Set (Cylinder M)) ⊆ retractDomain (E := E) (M := M) := by
  rintro ⟨t,s,x⟩ ⟨ht,_⟩
  have hs : 0 < s.val ∧ s.val < 1 := s.property
  have ht' : 0 ≤ t ∧ t ≤ 1 := by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1),mem_Icc] using ht
  change 0 < (1-t)*s.val+t/2 ∧ (1-t)*s.val+t/2 < 1
  have hm := mul_nonneg (sub_nonneg.mpr ht'.2) (le_of_lt hs.1)
  have hm' := mul_nonneg (sub_nonneg.mpr ht'.2) (le_of_lt (sub_pos.mpr hs.2))
  constructor
  · by_cases h : t=0
    · simpa [h] using hs.1
    · have hp : 0 < t := lt_of_le_of_ne ht'.1 (Ne.symm h)
      nlinarith
  · by_cases h : t=0
    · simpa [h] using hs.2
    · have hp : 0 < t := lt_of_le_of_ne ht'.1 (Ne.symm h)
      nlinarith

def retractHomotopy : ManifoldHomotopy.Data (E := ℝ × E) (M := Cylinder M)
    (V := ℝ × E) (N := Cylinder M) :=
  ⟨retractDomain,retractMap,retractMap_smooth,retractDomain_contains⟩

def middleSlice (x : M) : Cylinder M := (middle,x)

theorem retract_zero : (fun z : Cylinder M ↦ (retractHomotopy (E := E)).map (0,z))=id := by
  funext z
  change (projection ((1-(0 : ℝ))*z.1.val+0/2),z.2)=z
  simp only [sub_zero,one_mul,zero_div,add_zero,projection_apply]

theorem retract_one : (fun z : Cylinder M ↦ (retractHomotopy (E := E)).map (1,z))=middleSlice ∘ Prod.snd := by
  funext z
  change (projection ((1-(1 : ℝ))*z.1.val+1/2),z.2)=(middle,z.2)
  simp only [sub_self,zero_mul,zero_add]
  exact congrArg (fun s : Interval ↦ (s,z.2)) (projection_apply middle)

end ANNS.ManifoldCylinder
