module

public import ANNSUedaBridge.Window

/-! # ANNS V.4.6. Convex windows on the curve and a common subordinate atlas. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIII ComplexGeometry ANNS.ChapterIII.ComplexTangent
namespace ANNS.ChapterV.Surface
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5700
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {Z : Set X}
    {x : X} {z : Z} {J : Type} {Ω : Set X}
    {A : System Z J Ω} {m : ℕ}

local notation "E" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

open TopologicalSpace Metric Atlas

theorem Window.shrink (W : Window A z) :
    ∃ U : Opens Z, z ∈ U ∧ (U : Set Z) ⊆ W.frame.chart.source ∧
      Convex ℝ (coordsOn W.frame.inner U) := by
  let e := W.frame.chart
  have hz : z ∈ e.source := W.frame.here
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hz))
  let D := ball (e z) r
  let U : Opens Z := ⟨e.source ∩ e ⁻¹' D,e.isOpen_inter_preimage isOpen_ball⟩
  refine ⟨U,⟨hz,mem_ball_self hr⟩,inter_subset_left,?_⟩
  have he : e.target ∩ e.symm ⁻¹' (U : Set Z) = D := by
    ext y
    constructor
    · intro hy
      have h : e (e.symm y) ∈ D := hy.2.2
      rwa [e.right_inv hy.1] at h
    · intro hy
      exact ⟨hs hy,e.map_target (hs hy),show e (e.symm y) ∈ D by
        rwa [e.right_inv (hs hy)]⟩
  change Convex ℝ (e.target ∩ e.symm ⁻¹' (U : Set Z))
  rw [he]
  exact convex_ball _ _

structure Family (A : System Z J Ω) where
  box : ∀ i : Z, Window A i
  U : Z → Opens Z
  mem : ∀ i,i ∈ U i
  inside : ∀ i, (U i : Set Z) ⊆ (box i).frame.chart.source
  convex : ∀ i, Convex ℝ (coordsOn (box i).frame.inner (U i))

namespace Family

theorem exists_family (hs : Smooth Z) (A : System Z J Ω) : Nonempty (Family A) := by
  let W (z : Z) := Classical.choice (Window.exists_window hs A z)
  choose U hz hi hc using fun i => (W i).shrink
  exact ⟨W,U,hz,hi,hc⟩

variable (F : Family A)

def patches : NormalJet.Patches (modelAtlas X) Z Z 1 where
  point := id
  frame i := (F.box i).frame
  U := F.U
  cover := top_unique (fun z _ => Opens.mem_iSup.mpr ⟨z,F.mem z⟩)
  inside := F.inside
  convex := F.convex

include F in
theorem submanifold (hc : IsClosed Z) : IsSubmanifold (modelAtlas X) Z where
  closed := hc
  local_model z := ⟨1,1,⟨(F.box z).frame⟩⟩

theorem within {i : Z} (h : z ∈ F.U i) : z.val ∈ (F.box i).e.source := by
  rw [← (F.box i).frame_domain]
  exact F.inside i h

theorem domain {i : Z} (h : z ∈ F.U i) : z.val ∈ A.domain (F.box i).index :=
  (F.box i).sub (F.within h)

theorem equation {i : Z} (h : z ∈ F.U i) :
    F.patches.w i =ᶠ[𝓝 z.val] A.coord (F.box i).index := by
  filter_upwards [(F.box i).e.open_source.mem_nhds (F.within h)] with y hy
  exact (F.box i).eqn hy

end Family

end
end ANNS.ChapterV.Surface
