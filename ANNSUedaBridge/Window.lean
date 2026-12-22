module

public import ANNSUedaBridge.Good

/-! # ANNS V.4.6. Recentering an adapted product chart without changing the defining equation. -/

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

open Ueda.Extension

/-- At the chosen point both coordinates are zero. On the entire domain
the normal coordinate is the original defining equation, including its unit. -/
structure Window (A : System Z J Ω) (z : Z) where
  index : J
  e : OpenPartialHomeomorph X E
  hol : Bihol e
  here : z.val ∈ e.source
  zero : e z.val = 0
  sub : e.source ⊆ A.domain index
  eqn : EqOn (fun x => (e x).2) (A.coord index) e.source

namespace Window
variable (W : Window A z)

def adjusted (P : RegularProductChart Z) (z : Z) :=
  (P.chart.restrOpen P.domain P.domain_open).trans
    (Homeomorph.subRight (P.chart z.val)).toOpenPartialHomeomorph

omit [IsManifold I₂ ∞ X] in
theorem adjusted_source (P : RegularProductChart Z) :
    (adjusted P z).source = P.domain := by
  ext x
  change x ∈ (P.chart.source ∩ P.domain) ∩ (P.chart.restrOpen P.domain P.domain_open) ⁻¹' univ ↔ _
  exact ⟨fun h => h.1.2,fun h => ⟨⟨h.1,h⟩,trivial⟩⟩

omit [IsManifold I₂ ∞ X] in
theorem adjusted_hol (P : RegularProductChart Z) (z : Z) : Bihol (adjusted P z) where
  fwd := by
    rw [adjusted_source]
    exact P.forward_holomorphic.sub contMDiffOn_const
  inv := by
    intro t ht
    let F := fun p : E => p + P.chart z.val
    have hm := (adjusted P z).map_target ht
    rw [adjusted_source] at hm
    have he : P.chart ((adjusted P z).symm t) = F t := by
      have e : P.chart ((adjusted P z).symm t) - P.chart z.val = t :=
        (adjusted P z).right_inv ht
      exact sub_eq_iff_eq_add.mp e
    have hv : F t ∈ P.box := he ▸ (show P.chart ((adjusted P z).symm t) ∈ P.box from hm.2)
    have hi := P.inverse_holomorphic.contMDiffAt
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hv)
    have hf : ContDiff ℂ ∞ F := contDiff_id.add contDiff_const
    exact (hi.comp t hf.contMDiff.contMDiffAt).contMDiffWithinAt

theorem exists_window (hs : Smooth Z) (A : System Z J Ω) (z : Z) :
    Nonempty (Window A z) := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp (A.covers z.property)
  obtain ⟨P,hp,hsu,hco⟩ := box_at hs A.toCover j z.val ⟨z.property,hj⟩
  refine ⟨j,adjusted P z,adjusted_hol P z,?_,?_,?_,?_⟩
  · rw [adjusted_source]; exact hp.2
  · exact sub_self _
  · rw [adjusted_source]; exact hsu
  rw [adjusted_source]
  intro y hy
  change (P.chart y).2 - (P.chart z.val).2 = A.coord j y
  rw [(P.zero_iff _ hp.2).mpr hp.1,sub_zero]
  exact hco hy

def frame : Slice.Frame (modelAtlas X) z 1 1 where
  e := (encode W.e).e
  admitted := W.hol.admits
  mem := by rw [source]; exact W.here
  zero := by change pair.symm (W.e z.val) = 0; rw [W.zero,map_zero]
  locus y hy := by
    rw [source] at hy
    have h : y ∈ Z ↔ (W.e y).2 = 0 :=
      (A.zero_iff _ y (W.sub hy)).symm.trans (by rw [← W.eqn hy])
    rw [h]
    constructor
    · intro h'
      funext i
      fin_cases i
      exact h'
    intro h'
    exact congrFun h' 0

theorem frame_domain : W.frame.e.source = W.e.source := source W.e

theorem frame_w (y : X) : Slice.last 1 1 (W.frame.e y) 0 = (W.e y).2 := rfl

end Window

end
end ANNS.ChapterV.Surface
