module

public import ANNSUedaBridge.AffineConnected

/-! # ANNS V.4.10. Sublinear psh functions are constant on an open end. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}


open Plurisubharmonic
variable {D : Bundle A B J} {x : X} {y : Y} {u : Y → WithBot ℝ}
namespace Gauge
variable (p : Gauge D)

theorem into_interior [PreconnectedSpace X] (hn : ¬ D.HasSection)
    (hu : B.PshAt u y) (hm : ∀ z, p.ψ y ≤ p.ψ z → u z ≤ u y) :
    ∃ z, p.ψ y < p.ψ z ∧ u z = u y := by
  obtain ⟨P,hP⟩ := p.patches (D.π y)
  obtain ⟨L,hL,hr,h,h'⟩ := P.exterior hn hP
  have hc : A.PshAt (u ∘ L) (D.π y) := (show B.PshAt u (L (D.π y)) by rwa [hL]).comp hr
  have hmax : IsLocalMax (u ∘ L) (D.π y) := by
    filter_upwards [h] with t ht
    rw [comp_apply,comp_apply,hL]
    exact hm _ ht
  obtain ⟨t,ht,e⟩ := (h'.and_eventually (hc.local_maximum hmax)).exists
  rw [comp_apply,comp_apply,hL] at e
  exact ⟨_,ht,e⟩

theorem rigidity [ConnectedSpace X] [CompactSpace X] [T2Space X]
    (hn : ¬ D.HasSection) {r : ℝ} (hr : 0 < r)
    (hu : B.PshOn u {z | r ≤ p.ψ z}) (hs : Sublinear p.ψ u) :
    ∃ M : WithBot ℝ, ∀ y, r < p.ψ y → u y = M := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨w,_,he⟩ := p.onto x hr.le
  have ha : UpperSemicontinuousOn u {z | p.ψ z = r} :=
    hu.upper.mono (fun _ h => ge_of_eq h)
  obtain ⟨a,ha',hm⟩ := ha.exists_isMaxOn ⟨w,he⟩ (p.compact_level r)
  have ht : ∀ y, r ≤ p.ψ y → u y ≤ u a :=
    fun _ h => p.boundary_bound hn hr hu hs (fun _ e => hm e) h
  change p.ψ a = r at ha'
  obtain ⟨t,hz,e⟩ := p.into_interior hn (hu a ha'.ge) (fun z h => ht z (ha'.ge.trans h))
  rw [ha'] at hz
  have hU : B.PshOn u {z | r < p.ψ z} := fun z h => hu z ((show r < p.ψ z from h).le)
  exact ⟨u a,hU.maximum (isOpen_lt continuous_const p.continuous) (p.open_end hr)
    (fun z h => ht z (le_of_lt h)) hz e⟩

theorem infinity [ConnectedSpace X] [CompactSpace X] [T2Space X]
    (hn : ¬ D.HasSection) {K : Set Y} (hk : IsCompact K)
    (hu : B.PshOn u Kᶜ) (hs : Sublinear p.ψ u) :
    ∃ T : Set Y, IsCompact T ∧ K ⊆ T ∧ ∃ M : WithBot ℝ, ∀ y ∉ T, u y = M := by
  obtain ⟨C,hC⟩ := hk.bddAbove_image p.continuous.continuousOn
  let r := max C 0 + 1
  have hr : 0 < r := by unfold r; positivity
  have h (y) (hy : y ∈ K) : p.ψ y < r :=
    (hC (mem_image_of_mem _ hy)).trans_lt ((le_max_left C 0).trans_lt (lt_add_one _))
  obtain ⟨M,hm⟩ := p.rigidity hn hr (u := u) (fun y hy => hu y (fun e =>
    (h y e).not_ge hy)) hs
  exact ⟨_,p.compact r,fun y hy => (h y hy).le,M,fun y hy => hm y (lt_of_not_ge hy)⟩

end Gauge

end
end ANNS.ChapterV.Affine
