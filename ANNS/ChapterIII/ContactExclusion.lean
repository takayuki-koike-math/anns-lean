module

public import ANNS.ChapterIII.DistanceContact

public import ANNS.ChapterIII.DiscContinuity

/-! # ANNS §2.10. A locally holomorphically convex boundary excludes quadratic contact -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Metric Filter Real Comparison
variable {z w : ℂ} {g : ℂ → ℂ} {r ε : ℝ} {x p : H n}
variable {F L D : ℂ → H n}

def deform (F D : ℂ → H n) (s : ℝ) (y : ℂ) := F y + (s:ℂ) • D y

theorem deform_zero (F D : ℂ → H n) (y : ℂ) : deform F D 0 y = F y := by
  simp [deform]

theorem deform_continuous (a : AnalyticAt ℂ F w) (d : AnalyticAt ℂ D w) {s : ℝ} :
    ContinuousAt (fun p : ℂ × ℝ => deform F D p.2 p.1) (w,s) :=
  (a.continuousAt.comp continuousAt_fst).add
    ((Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).smul
      (d.continuousAt.comp continuousAt_fst))

theorem Contact.impossible (b : Contact Ω z F)
    {V : Opens (H n)} (i : F z ∈ V) (h : DomainConvex (Ω ⊓ V)) : False := by
  obtain ⟨D,r,d,t,j⟩ := b.inward
  have y : (fun p : ℂ × ℝ => deform F D p.2 p.1) ⁻¹' (V : Set (H n)) ∈ 𝓝 (z,(0:ℝ)) :=
    (deform_continuous b.analytic d).preimage_mem_nhds
      (V.isOpen.mem_nhds (by change deform F D 0 z ∈ V; rw [deform_zero]; exact i))
  obtain ⟨W,m,S,l,k⟩ := mem_nhds_prod_iff.mp y
  obtain ⟨δ,v,u⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem l (gt_mem_nhds t))
  have e (s : ℝ) (hs : s ∈ Icc 0 δ) : s ∈ S ∧ s < r :=
    u (by simpa [mem_closedBall,Real.norm_eq_abs,abs_of_nonneg hs.1] using hs.2)
  obtain ⟨R,a,o⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem m
    ((b.analytic.eventually_analyticAt.and d.eventually_analyticAt).and
      (j.and b.punctured)))
  let T := sphere z R ×ˢ Icc (0:ℝ) δ
  let J := fun p : ℂ × ℝ => deform F D p.2 p.1
  have c : IsCompact (J '' T) := by
    apply ((isCompact_sphere z R).prod isCompact_Icc).image_of_continuousOn
    intro p hp
    have f := (o (sphere_subset_closedBall hp.1)).2.1
    exact (deform_continuous f.1 f.2).continuousWithinAt
  have q : J '' T ⊆ (Ω ⊓ V : Opens (H n)) := by
    rintro _ ⟨⟨y,s⟩,⟨hy,hs⟩,rfl⟩
    change s ∈ Icc 0 δ at hs
    change y ∈ sphere z R at hy
    have n := o (sphere_subset_closedBall hy)
    refine ⟨?_,k (a := (y,s)) ⟨n.1,(e _ hs).1⟩⟩
    rcases hs.1.eq_or_lt with p|p
    · subst s
      rw [show J (y,0) = F y from deform_zero F D y]
      apply n.2.2.2
      rintro rfl
      exact a.ne (by simpa using mem_sphere.mp hy)
    · exact n.2.2.1 _ ⟨p,(e s hs).2⟩
  apply b.hit
  have le : Tendsto (fun s => deform F D s z) (𝓝[>] 0) (𝓝 (F z)) := by
    have cc : Continuous (fun s => deform F D s z) := by unfold deform; fun_prop
    simpa only [deform_zero] using (cc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  suffices F z ∈ (Ω ⊓ V : Opens (H n)) from this.1
  refine continuity_principle h (G := deform F D) (z := z) a c q ?_ le
  filter_upwards [Ioo_mem_nhdsGT v] with s hs
  have w := e s ⟨hs.1.le,hs.2.le⟩
  refine ⟨fun y hy => ?_,fun y hy => ?_,fun y hy => ⟨(y,s),⟨hy,hs.1.le,hs.2.le⟩,rfl⟩⟩
  · have n := (o hy).2.1
    have dy : AnalyticAt ℂ ((s:ℂ) • D) y := n.2.const_smul
    exact n.1.add dy
  · have n := o hy
    exact ⟨n.2.2.1 _ ⟨hs.1,w.2⟩,k (a := (y,s)) ⟨n.1,w.1⟩⟩

end ANNS.ChapterIII.Cartan.Boundary


