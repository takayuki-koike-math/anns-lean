module

public import ANNSUedaBridge.Koike410PAnalyticOverlap

/-! # ANNS V.4.10. Mixed transitions between finite and reciprocal charts -/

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
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

variable [Nonempty Y]

def finite (D : Presentation B J L) : OpenPartialHomeomorph (Total D) Y :=
  (Topology.IsOpenEmbedding.toOpenPartialHomeomorph (embed D) (open_embedding D)).symm

theorem finite_source (D : Presentation B J L) :
    (finite D).source = range (embed D) :=
  Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ (open_embedding D)

theorem finite_target (D : Presentation B J L) : (finite D).target = univ := rfl

theorem finite_embed (D : Presentation B J L) (y : Y) : finite D (embed D y) = y :=
  (finite D).right_inv (show y ∈ (finite D).target from trivial)

theorem embed_finite {z : Total D} (h : z ∈ (finite D).source) :
    embed D (finite D z) = z := (finite D).left_inv h

theorem param_finite {p : X × ℂ} :
    param D i p ∈ (finite D).source ↔ p.2 ≠ 0 := by
  rcases p with ⟨x,z⟩
  constructor
  · intro h e
    change z = 0 at e
    rw [e,param_zero,finite_source] at h
    exact outside D x h
  · intro h
    rw [param_ne D i x h,finite_source]
    exact mem_range_self _

theorem finite_param {p : X × ℂ} (hv : p.2 ≠ 0) :
    finite D (param D i p) = D.put i (p.1,p.2⁻¹) := by
  rcases p with ⟨x,z⟩
  rw [param_ne D i x hv,finite_embed]

variable [T2Space X] [T2Space Y]

omit [Nonempty Y] in
theorem to_reciprocal (h : embed D y ∈ (chart D i).source) :
    B.RegularAt (A.prod line) (chart D i ∘ embed D) y := by
  obtain ⟨hx,hw⟩ := (embed_source _).mp h
  apply ((D.reg y).pair (line_iff.mpr (good_inv (D.good i y hx) hw))).congr
  filter_upwards [(continuous_embed D).continuousAt.preimage_mem_nhds
    ((chart D i).open_source.mem_nhds h)] with z hz
  obtain ⟨a,b⟩ := (embed_source _).mp hz
  exact (chart_embed a b).symm

omit [T2Space X] [T2Space Y] in
theorem from_reciprocal {p : X × ℂ} (hp : p.1 ∈ D.U i)
    (h : param D i p ∈ (finite D).source) :
    (A.prod line).RegularAt B (finite D ∘ param D i) p := by
  have hv := param_finite.mp h
  let F : X × ℂ → X × ℂ := fun z => (z.1,z.2⁻¹)
  have reg : (A.prod line).RegularAt (A.prod line) F p :=
    (Atlas.fst A line p).pair (line_iff.mpr (good_inv (line_iff.mp (Atlas.snd A line p)) hv))
  apply ((D.inv i p.1 p.2⁻¹ hp).comp (F := F) reg).congr
  filter_upwards [continuousAt_snd.eventually_ne hv] with q hq
  exact (finite_param hq).symm

end Projective

end
end ANNS.ChapterV.Affine
