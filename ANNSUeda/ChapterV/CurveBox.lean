module

public import ANNSUeda.ChapterV.NormalBall
public import ANNSUeda.RegularCurve

/-! # ANNS V.4.6(ii). A local basis of connected deleted neighborhoods at a smooth point. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

open ANNS.ChapterIV.SmoothCurve
open Ueda
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
  {p : Z} {J : Type} {Ω : Set X} {A : System Z J Ω}
open Metric
variable {x : X} {U V W : Set X}

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] in
theorem curve_box (hs : ANNS.ChapterIV.SmoothCurve.Smooth Z) (hx : x ∈ Z) (hu : U ∈ 𝓝 x) :
    ∃ W : Set X,IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ IsPreconnected (W \ Z) := by
  obtain ⟨e,he,_,_,hz⟩ := hs x hx
  have he' : (e x).2 = 0 := (hz x he).mp hx
  have ht := e.open_target.mem_nhds (e.map_source he)
  have hc : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv he] using (e.continuousAt_symm (e.map_source he)).tendsto
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (hc hu : e.symm ⁻¹' U ∈ 𝓝 (e x)))
  let P := ball (e x).1 r ×ˢ (ball (0:ℂ) r \ {0})
  have hp : IsPreconnected P := (convex_ball (e x).1 r).isPreconnected.prod (punctured_ball hr)
  have hm (y : ℂ × ℂ) : y ∈ P ↔ y ∈ ball (e x) r ∧ y.2 ≠ 0 := by
    simp [P,mem_ball,Prod.dist_eq,he',max_lt_iff,and_assoc]
  refine ⟨e.symm '' ball (e x) r,
    e.symm.isOpen_image_of_subset_source isOpen_ball (hb.trans inter_subset_left),
    ⟨e x,mem_ball_self hr,e.left_inv he⟩,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (hb hy).2
  have heq : e.symm '' P = e.symm '' ball (e x) r \ Z := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨h,hne⟩ := (hm y).mp hy
      have ht' := (hb h).1
      refine ⟨⟨y,h,rfl⟩,fun hn => hne ?_⟩
      simpa only [e.right_inv ht'] using (hz _ (e.map_target ht')).mp hn
    · rintro ⟨⟨y,hy,rfl⟩,hn⟩
      refine ⟨y,(hm y).mpr ⟨hy,fun hh => hn ((hz _ (e.map_target (hb hy).1)).mpr ?_)⟩,rfl⟩
      rwa [e.right_inv (hb hy).1]
  rw [← heq]
  exact hp.image e.symm (e.symm.continuousOn.mono fun y hy => (hb ((hm y).mp hy).1).1)

end
end ANNS.ChapterV
