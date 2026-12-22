module

public import ANNS.ChapterIII.WeierstrassAnalyticGraph
public import ANNS.ChapterIII.WeierstrassAtlasComponent
public import ANNS.ChapterIII.WeierstrassPieces

/-! # Analytic recovery and sign tests in finite coordinate models -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying ComplexTangent CWBridge WeierstrassLift

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : X → Chart X} {A : Set X} {n : ℕ} {x : X} {q : E → X} {v : E}

def ChartRule (C : X → Chart X) (x : X) (R : X → X → Prop) : Prop :=
  Rule ((C x).e x) (fun y z => R ((C x).e.symm y) ((C x).e.symm z))

theorem Semianalytic.chart_rule (h : Semianalytic C A) (ha : RealAtlas C n) (x : X) :
    ChartRule C x (fun y z => y ∈ A ↔ z ∈ A) := by
  obtain ⟨J,t,g,D,hg,hd,he⟩ := h x
  let e := (C x).e
  have hx : x ∈ e.source := ha.2.1 x
  refine ⟨J,t,g,e.target ∩ e.symm ⁻¹' D,hg,
    inter_mem (e.open_target.mem_nhds (e.map_source hx)) (e.tendsto_symm hx hd),?_⟩
  intro y hy z hz h
  apply he _ hy.2 _ hz.2
  intro j
  change MatchSign (g j (e (e.symm y))) (g j (e (e.symm z)))
  rw [e.right_inv hy.1,e.right_inv hz.1]
  exact h j

theorem ChartRule.pull {R : X → X → Prop} (h : ChartRule C x R) (hx : x ∈ (C x).e.source)
    (hq : ContinuousAt q v) (he : q v = x)
    (hu : AnalyticAt ℝ ((C x).e ∘ q) v) : Rule v (fun y z => R (q y) (q z)) := by
  let e := (C x).e
  have hp : Rule (e (q v)) (fun y z => R (e.symm y) (e.symm z)) := by
    rw [he]
    exact h
  refine (Rule.comp hu hp).near
    (hq.preimage_mem_nhds (e.open_source.mem_nhds (show q v ∈ e.source by rwa [he]))) ?_
  intro y hy z hz h'
  change R (e.symm (e (q y))) (e.symm (e (q z))) at h'
  rwa [e.left_inv hy,e.left_inv hz] at h'

/-- The weight and the weighted coordinates recover a point near each
point of interest. Only the coordinate expression of the inverse needs
to be analytic. The image test includes the inactive coordinates. -/
def Recovered (C : X → Chart X) (f : X → E) (x : X) : Prop :=
  ∃ q : E → X, q (f x) = x ∧ ContinuousAt q (f x) ∧
    AnalyticAt ℝ ((C x).e ∘ q) (f x) ∧
    (∀ᶠ y in 𝓝 (f x), ∀ u : X, f u = y → q y = u) ∧
    Rule (f x) (fun y z => y = f (q y) ↔ z = f (q z))

theorem Recovered.injective {f : X → E} (h : Recovered C f x) {u : X} (he : f x = f u) :
    x = u := by
  obtain ⟨q,hq,_,_,he',_⟩ := h
  exact hq.symm.trans (he'.self_of_nhds u he.symm)

theorem Recovered.push {K : Set X} {R : X → X → Prop} {f : X → E}
    (h : Recovered C f x) (hx : x ∈ (C x).e.source)
    (hr : ChartRule C x R) (hk : ChartRule C x (fun y z => y ∈ K ↔ z ∈ K)) :
    Rule (f x) (fun y z => (y ∈ f '' K ↔ z ∈ f '' K) ∧
      ∀ a b, f a = y → f b = z → R a b) := by
  obtain ⟨q,hq,hc,ha,he,hg⟩ := h
  have eq (y : E) (hy : ∀ u : X, f u = y → q y = u) :
      y ∈ f '' K ↔ y = f (q y) ∧ q y ∈ K := by
    constructor
    · rintro ⟨u,hu,h⟩
      rw [hy _ h]
      exact ⟨h.symm,hu⟩
    exact fun h => ⟨_,h.2,h.1.symm⟩
  refine (hg.and ((hk.pull hx hc hq ha).and (hr.pull hx hc hq ha))).near he ?_
  intro y hy z hz e
  refine ⟨(eq y hy).trans ((and_congr e.1 e.2.1).trans (eq z hz).symm),?_⟩
  intro a b h1 h2
  have e' := e.2.2
  rwa [hy a h1,hz b h2] at e'

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
