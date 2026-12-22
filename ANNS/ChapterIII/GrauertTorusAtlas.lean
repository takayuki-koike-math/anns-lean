module

public import ANNS.ChapterIII.GrauertTorus
public import ANNS.ChapterIII.UnderlyingSmooth

/-! # ANNS III.2.190. The quotient complex structure with all local inverse charts admissible -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1870000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}

def localChart (θ : ℝ) (p : H 2) : Chart T := ⟨2,(cover θ).liftChart p⟩

theorem transition (θ : ℝ) (p q : H 2) {x : T}
    (h : x ∈ (localChart θ p).e.source) (k : x ∈ (localChart θ q).e.source) :
    Chart.RegularAt (localChart θ p) (localChart θ q) id x := by
  let C := cover θ
  let e := (C.liftChart p).symm.trans (C.liftChart q)
  have hp : x ∈ (C.liftChart p).source := h
  have he : C.liftChart p x ∈ e.source :=
    ⟨(C.liftChart p).map_source hp,show (C.liftChart p).symm (C.liftChart p x) ∈
      (C.liftChart q).source by rw [(C.liftChart p).left_inv hp]; exact k⟩
  have b : ∀ z ∈ e.source, C.projection (e z) = C.projection z := by
    intro z hz
    have hy : (C.liftChart p).symm z ∈ (C.liftChart q).source := hz.2
    simpa only [e,OpenPartialHomeomorph.trans_apply,C.liftChart_symm] using
      (C.liftChart q).left_inv hy
  have v := C.lift_eventually_translation e.open_source e.continuousOn b he
  refine ⟨continuousAt_id,?_⟩
  change AnalyticAt ℂ e (C.liftChart p x)
  exact (analyticAt_id.add analyticAt_const).congr v.symm

def torusAtlas (θ : ℝ) : Atlas T where
  chart x := localChart θ ((cover θ).representative x)
  mem := (cover θ).mem_chart_source
  transition x y := transition θ ((cover θ).representative x) ((cover θ).representative y)

theorem dim (θ : ℝ) : (torusAtlas θ).Pure 2 := fun _ => rfl

theorem compact_torus (θ : ℝ) :
    IsComplexManifold (torusAtlas θ).object ∧ CompactSpace (torusAtlas θ).object.space :=
  ⟨(torusAtlas θ).manifold,inferInstanceAs (CompactSpace T)⟩

theorem admitted (θ : ℝ) (z : H 2) : (torusAtlas θ).Admits (localChart θ z) := by
  intro x hx
  exact ⟨transition θ _ _ ((torusAtlas θ).mem x) hx,transition θ _ _ hx ((torusAtlas θ).mem x)⟩

theorem source (θ : ℝ) (z : H 2) : πθ θ z ∈ (localChart θ z).e.source :=
  (cover θ).local_homeomorph.apply_self_mem_localInverseAt_source

theorem apply_projection (θ : ℝ) (z : H 2) : (cover θ).liftChart z (πθ θ z) = z := by
  have h : z ∈ ((cover θ).liftChart z).target :=
    (cover θ).local_homeomorph.self_mem_localInverseAt_target
  have e := ((cover θ).liftChart z).right_inv h
  rw [(cover θ).liftChart_symm] at e
  exact e

theorem good_iff (θ : ℝ) (f : T → ℂ) (z : H 2) :
    (torusAtlas θ).Good f (πθ θ z) ↔ AnalyticAt ℂ (f ∘ πθ θ) z := by
  rw [Atlas.good_iff (admitted θ z) (source θ z)]
  change AnalyticAt ℂ (f ∘ ((cover θ).liftChart z).symm)
    ((cover θ).liftChart z (πθ θ z)) ↔ _
  rw [apply_projection,(cover θ).liftChart_symm]
  rfl

end ANNS.ChapterIII.GrauertTorus
