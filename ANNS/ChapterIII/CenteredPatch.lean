module

public import ANNS.ChapterIII.CompactPrincipalization
public import ANNS.ChapterIII.GradientInequality
public import ANNS.ChapterIII.DomainFunctions
public import ANNS.ChapterIII.ChartFromInverse

/-! # ANNS III.2.57 and III.2.71. Centering model charts and holomorphic maps in the ambient vector space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

namespace GradientBridge

open Crossings Principal Along ANNS.ChapterIII ANNS.ChapterIII.Gradient

variable {F : H n → ℂ} {a : H n}

def centered (b : Patch R x) : OpenPartialHomeomorph R.space (H b.dim) :=
  b.toChart.e.trans (Atlas.translate b.center.val)

theorem mem_centered (b : Patch R x) : x ∈ (centered b).source :=
  ⟨b.center_mem,mem_univ _⟩

theorem at_center (b : Patch R x) : centered b x = 0 := by
  change (show H b.dim from b.toChart.e x) - b.center.val = 0
  exact sub_eq_zero.mpr ((congrArg b.toChart.e b.atCenter.symm).trans (b.chart_i _))

theorem centered_symm (b : Patch R x) (p : b.V) :
    (centered b).symm (p.val - b.center.val) = b.i.val.base p := by
  change b.toChart.e.symm (p.val - b.center.val + b.center.val) = _
  rw [sub_add_cancel]
  exact b.symm_chart p

theorem translated {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : H m → E} {p : H m} (h : AnalyticAt ℂ g p) :
    AnalyticAt ℂ (fun z ↦ g (z + p)) 0 := by
  have he : AnalyticAt ℂ g ((fun z ↦ z + p) 0) := by simpa using h
  have ht : AnalyticAt ℂ (fun z ↦ z + p) 0 := analyticAt_id.add analyticAt_const
  exact he.comp (f := fun z ↦ z + p) ht

theorem projection (π : R ⟶ model D) (b : Patch R x) :
    AnalyticAt ℂ ((fun p ↦ (π.val.base p).val) ∘ (centered b).symm) 0 := by
  let ρ : H b.dim → H n := fun z ↦ (π.val.base (b.toChart.e.symm z)).val
  have e : ∀ q : b.V, ((b.i ≫ π).val.base q).val = ρ q.val := by
    intro q
    dsimp only [ρ]
    rw [b.symm_chart]
    rfl
  exact translated ((Atlas.domain_map_iff b.center e).mp
    (Atlas.regular_of_morphism (b.i ≫ π) b.center))

theorem near (p : D) {W : Opens D} (hp : p ∈ W) :
    ∀ᶠ z in 𝓝 (0 : H n), ∃ q : W, q.val.val - p.val = z := by
  have h : ∀ᶠ z in 𝓝 p.val, z ∈ (Subtype.val : D → H n) '' W :=
    (D.isOpen.isOpenMap_subtypeVal _ W.isOpen).mem_nhds ⟨p,hp,rfl⟩
  have ht : Tendsto (fun z ↦ z + p.val) (𝓝 0) (𝓝 p.val) := by
    simpa [Function.comp_def] using (show ContinuousAt (fun z : H n ↦ z + p.val) 0 from
      continuousAt_id.add continuousAt_const).tendsto
  filter_upwards [ht.eventually h] with z hz
  obtain ⟨q,hq,he⟩ := hz
  exact ⟨⟨q,hq⟩,sub_eq_iff_eq_add.mpr he⟩

end GradientBridge

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
