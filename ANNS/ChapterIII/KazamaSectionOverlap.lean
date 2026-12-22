module

public import ANNS.ChapterIII.KazamaSectionCharts

/-! # ANNS III.2.199. Gluing on the disjoint overlaps and commuting with the true sheaf differential -/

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
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)

def sewn (A : Windows a) (g : E1 A U) (x : ℂ × ℂ) :=
  if x ∈ patch U A.m A.M then rep g.1 x else rep g.2 x

theorem sewn_middle (g : E1 A U) (h : x ∈ patch U A.m A.M) : sewn A g x = rep g.1 x :=
  ite_eq_left h

theorem sewn_seam (g : E1 A U) (h : x ∈ patch U A.l A.h) : sewn A g x = rep g.2 x :=
  ite_eq_right fun e => Set.disjoint_left.mp (split_disjoint A U) e h

theorem sewn_hol (g : E1 A U) : AnalyticOnNhd ℂ (sewn A g) (joint A U).D := by
  rintro x (h|h)
  · apply (regular_rep g.1 _ h).congr
    filter_upwards [(patch_open U _ _).eventually_mem h] with y hy
    exact (sewn_middle A g hy).symm
  apply (regular_rep g.2 _ h).congr
  filter_upwards [(patch_open U _ _).eventually_mem h] with y hy
  exact (sewn_seam A g hy).symm

def assemble (g : E1 A U) : O A hu (intersection A hu U) :=
  rst (ringModule A hu) (intersection_eq A hu c).le (realize A hu (joint A U) (sewn_hol A g))

theorem assemble_at (g : E1 A U) (hx : x ∈ (joint A U).D)
    (j : π A hu x ∈ intersection A hu U) :
    pointValue A hu (assemble A hu c g) ⟨π A hu x,j⟩ = sewn A g x :=
  realize_eval A hu (joint A U) (sewn_hol A g) hx

theorem overlaps_assemble (g : E1 A U) : overlaps A hu c (assemble A hu c g) = g := by
  apply Prod.ext
  · apply band_ext
    intro x
    rw [read_mid,assemble_at A hu c g (Or.inl x.property),sewn_middle A g x.property,read_eq]
  apply band_ext
  intro x
  rw [read_seam,assemble_at A hu c g (Or.inr x.property),sewn_seam A g x.property,read_eq]

def overlapIso : O A hu (intersection A hu U) ≃ₗ[ℂ] E1 A U :=
  { overlaps A hu c with
    invFun := assemble A hu c
    right_inv := overlaps_assemble A hu c
    left_inv := fun _ => overlap_inj A hu c (overlaps_assemble A hu c _) }

abbrev chartPair (U : Opens ℂ) :=
  O A hu (firstRegion A hu U) × O A hu (secondRegion A hu U)

def boundary (U : Opens ℂ) : chartPair A hu U →ₗ[ℂ] O A hu (intersection A hu U) :=
  -diff (X:=base A hu) (ringModule A hu) _ _

theorem boundary_value (f : chartPair A hu U) (v : intersection A hu U) :
    pointValue A hu (boundary A hu U f) v = pointValue A hu f.2 ⟨v.val,v.property.2⟩ -
      pointValue A hu f.1 ⟨v.val,v.property.1⟩ := by
  rcases f with ⟨b,d⟩
  have e := diff_apply (X:=base A hu) (M:=ringModule A hu) (U:=firstRegion A hu U)
    (V:=secondRegion A hu U) b d
  exact congrArg (fun t => pointValue A hu t v) ((congrArg Neg.neg e).trans (neg_sub _ _))

theorem boundary_chart (f : chartPair A hu U) :
    overlaps A hu c (boundary A hu U f) = differential A (c hu) (pieces A hu U f) := by
  apply Prod.ext
  · apply band_ext
    intro x
    rw [read_mid,boundary_value,middle_apply]
    exact congrArg₂ (· - ·)
      (rep_second A hu f (x:=x.val) ⟨⟨x.property.1.1,x.property.1.2.trans A.max_lt_top⟩,
        x.property.2⟩).symm
      (rep_first A hu f (x:=x.val) ⟨⟨A.lm.trans x.property.1.1,x.property.1.2⟩,x.property.2⟩).symm
  apply band_ext
  intro x
  rw [read_seam,boundary_value,seam_apply]
  have e : π A hu (twist a u x.val) = π A hu x.val := by
    simpa only [iter_one] using π_iter A hu 1 (from_annulus A.pos x.property.1)
  exact congrArg₂ (· - ·)
    ((congrArg (pointValue A hu f.2) (Subtype.ext e.symm)).trans
      (rep_second A hu f (x:=twist a u x.val) ⟨A.shift_seam x.property.1,c hu _ x.property.2⟩).symm)
    (rep_first A hu f (x:=x.val) ⟨⟨x.property.1.1,x.property.1.2.trans A.below⟩,
      x.property.2⟩).symm

end ANNS.ChapterIII.Kazama.Suspension
