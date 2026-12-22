module

public import ANNS.ChapterIII.GrauertFrontier
public import ANNS.ChapterIII.GrauertFlat

/-! # ANNS III.2.190. One-sided and two-sided boundaries in the same inverse covering charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1910000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}
open Hypersurface Defining LeviLeaf Plurisubharmonic.Chain Jet
variable {z : H 2} {x : T}

theorem near_left (θ : ℝ) (p : a < b) (j : b < a+1) (h : axis z = a) :
    ∀ᶠ w in 𝓝 z, πθ θ w ∈ band a b ↔ -cut a w < 0 := by
  have e : axis z ∈ Ioo (b-1) b := by rw [h];exact ⟨by linarith,p⟩
  filter_upwards [axis.continuous.continuousAt.eventually (isOpen_Ioo.eventually_mem e)] with w hw
  rw [cut,neg_lt_zero,sub_pos]
  constructor
  · rintro ⟨r,t,u⟩
    have i : r ∈ Ico (b-1) (b-1+1) := by constructor <;> linarith [t.1,t.2]
    have k : axis w ∈ Ico (b-1) (b-1+1) := by constructor <;> linarith [hw.1,hw.2]
    rw [← AddCircle.injOn_coe_Ico 1 (b-1) i k u]
    exact t.1
  exact fun i => ⟨axis w,⟨i,hw.2⟩,rfl⟩

theorem near_right (θ : ℝ) (p : a < b) (j : b < a+1) (h : axis z = b) :
    ∀ᶠ w in 𝓝 z, πθ θ w ∈ band a b ↔ cut b w < 0 := by
  have e : axis z ∈ Ioo a (a+1) := by rw [h];exact ⟨p,j⟩
  filter_upwards [axis.continuous.continuousAt.eventually (isOpen_Ioo.eventually_mem e)] with w hw
  rw [cut,sub_neg]
  constructor
  · rintro ⟨r,t,u⟩
    have i : r ∈ Ico a (a+1) := ⟨t.1.le,t.2.trans j⟩
    have k : axis w ∈ Ico a (a+1) := ⟨hw.1.le,hw.2⟩
    rw [← AddCircle.injOn_coe_Ico 1 a i k u]
    exact t.2
  exact fun i => ⟨axis w,⟨hw.1,i⟩,rfl⟩

theorem near_middle (θ : ℝ) (h : axis z = 0) :
    ∀ᶠ w in 𝓝 z, πθ θ w ∈ band 0 1 ↔ cut 0 w ≠ 0 := by
  filter_upwards [projection_level θ h] with w hw
  change πθ θ w ∈ (band 0 1 : Set T) ↔ _
  rw [punctured,mem_compl_iff,hw]

theorem boundary_chart (θ : ℝ) (h : axis z = c)
    {U : Opens T} (t : ∀ᶠ x in 𝓝 (πθ θ z), x ∈ frontier (U : Set T) ↔ x ∈ level c) :
    Defines (πθ θ ⁻¹' frontier (U : Set T)) ⊤ (cut c) z := by
  have ht : ∀ᶠ w in 𝓝 z, πθ θ w ∈ frontier (U : Set T) ↔ πθ θ w ∈ level c :=
    (cover θ).local_homeomorph.continuous.continuousAt.eventually t
  have k := (ht.and (projection_level θ h)).mono fun _ j => j.1.trans j.2
  exact ⟨k.self_of_nhds.mpr (sub_eq_zero.mpr h),Eventually.of_forall fun u =>
    (cut_analytic c u).contDiffAt,k,cut_regular _ _⟩

theorem neg_cut {S : Set (H 2)} (h : Defines S ⊤ (cut c) z) :
    Defines S ⊤ (fun t => -cut c t) z ∧ FlatAt (fun t => -cut c t) z := by
  have d (t : H 2) : fderiv ℝ (fun v => -cut c v) t = -axis := by
    exact ((axis.hasFDerivAt.sub_const c).neg).fderiv
  constructor
  · refine ⟨h.mem,Eventually.of_forall fun t => (cut_analytic c t).contDiffAt.neg,?_,?_⟩
    · exact h.zeroSet.mono fun _ j => j.trans neg_eq_zero.symm
    rw [d,neg_ne_zero]
    simpa only [cut_diff] using h.regular
  intro v _ w _
  rw [mixed (cut_analytic c z).contDiffAt.neg]
  simp [sndD,funext d,four]

theorem one_sided (θ : ℝ) (p : a < b) (j : b < a+1)
    (hx : x ∈ frontier (band a b : Set T)) :
    ∃ (e : Chart T) (r : H e.dim → ℝ), (torusAtlas θ).Admits e ∧ x ∈ e.e.source ∧
      Defines (e.e.symm ⁻¹' frontier (band a b : Set T)) ⊤ r (e.e x) ∧
      AnalyticAt ℝ r (e.e x) ∧ FlatAt r (e.e x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ band a b ↔ r (e.e y) < 0 := by
  rw [band_frontier p j.le] at hx
  rcases hx with h|h
  · obtain ⟨u,t,rfl⟩ := lift_level θ h
    have k := boundary_chart θ (z:=u) (c:=a) (U:=band a b) t (by
      filter_upwards [((level_compact b).isClosed.isOpen_compl.eventually_mem
        (Set.disjoint_left.mp (levels_disjoint p j) h))] with y hy
      rw [band_frontier p j.le,mem_union,or_iff_left hy])
    let e := (cover θ).liftChart u
    refine ⟨localChart θ u,fun v => -cut a v,admitted _ _,source _ _,?_⟩
    change Defines (e.symm ⁻¹' _) ⊤ _ (e _) ∧ AnalyticAt ℝ _ (e _) ∧ FlatAt _ (e _) ∧ _
    have q : e (πθ θ u) = u := apply_projection _ _
    rw [q,show ⇑e.symm = ⇑(πθ θ) from (cover θ).liftChart_symm _]
    refine ⟨(neg_cut k).1,(cut_analytic _ _).neg,(neg_cut k).2,?_⟩
    have m : πθ θ u ∈ e.source := source _ _
    have w := near_left θ p j (z:=u) t
    rw [← q] at w
    filter_upwards [(e.continuousAt m).eventually w,e.eventually_left_inverse m] with y hy ey
    rw [show ⇑e.symm = ⇑(πθ θ) from (cover θ).liftChart_symm _] at ey
    rw [ey] at hy
    exact hy
  · obtain ⟨u,t,rfl⟩ := lift_level θ h
    have k := boundary_chart θ (z:=u) (c:=b) (U:=band a b) t (by
      filter_upwards [((level_compact a).isClosed.isOpen_compl.eventually_mem
        (Set.disjoint_left.mp (levels_disjoint p j).symm h))] with y hy
      rw [band_frontier p j.le,mem_union,or_iff_right hy])
    let e := (cover θ).liftChart u
    refine ⟨localChart θ u,cut b,admitted _ _,source _ _,?_⟩
    change Defines (e.symm ⁻¹' _) ⊤ _ (e _) ∧ AnalyticAt ℝ _ (e _) ∧ FlatAt _ (e _) ∧ _
    have q : e (πθ θ u) = u := apply_projection _ _
    rw [q,show ⇑e.symm = ⇑(πθ θ) from (cover θ).liftChart_symm _]
    refine ⟨k,cut_analytic _ _,cut_flat _ _,?_⟩
    have m : πθ θ u ∈ e.source := source _ _
    have w := near_right θ p j (z:=u) t
    rw [← q] at w
    filter_upwards [(e.continuousAt m).eventually w,e.eventually_left_inverse m] with y hy ey
    rw [show ⇑e.symm = ⇑(πθ θ) from (cover θ).liftChart_symm _] at ey
    rw [ey] at hy
    exact hy

theorem two_sided (θ : ℝ) (hx : x ∈ frontier (band 0 1 : Set T)) :
    ∃ (e : Chart T) (r : H e.dim → ℝ), (torusAtlas θ).Admits e ∧ x ∈ e.e.source ∧
      Defines (e.e.symm ⁻¹' frontier (band 0 1 : Set T)) ⊤ r (e.e x) ∧
      AnalyticAt ℝ r (e.e x) ∧ FlatAt r (e.e x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ band 0 1 ↔ r (e.e y) ≠ 0 := by
  rw [middle_frontier] at hx
  obtain ⟨u,t,rfl⟩ := lift_level θ hx
  have k := boundary_chart θ (z:=u) (c:=0) (U:=band 0 1) t (by
    rw [middle_frontier]
    exact Eventually.of_forall fun _ => Iff.rfl)
  let e := (cover θ).liftChart u
  refine ⟨localChart θ u,cut 0,admitted _ _,source _ _,?_⟩
  change Defines (e.symm ⁻¹' _) ⊤ _ (e _) ∧ AnalyticAt ℝ _ (e _) ∧ FlatAt _ (e _) ∧ _
  have q : e (πθ θ u) = u := apply_projection _ _
  rw [q,show ⇑e.symm = ⇑(πθ θ) from (cover θ).liftChart_symm _]
  refine ⟨k,cut_analytic _ _,cut_flat _ _,?_⟩
  have m : πθ θ u ∈ e.source := source _ _
  have w := near_middle θ (z:=u) t
  rw [← q] at w
  filter_upwards [(e.continuousAt m).eventually w,e.eventually_left_inverse m] with y hy ey
  rw [show ⇑e.symm = ⇑(πθ θ) from (cover θ).liftChart_symm _] at ey
  rw [ey] at hy
  exact hy

end ANNS.ChapterIII.GrauertTorus

