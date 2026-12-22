module

public import ANNSUeda.Suspension.LinearModel

/-! # ANNS IV.7. A common neighbourhood with exact unitary transition laws. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open SmoothCurve
variable (b : Germ)

def allowed := b.e.source ∩ interior {t | b.e (S.f t) = S.μ * b.e t}

def LinLaw : Prop := ∀ᶠ t in 𝓝 (0:ℂ), b.e (S.f t) = S.μ * b.e t

def localPatch (i : ℂ) := (S.chart i).source ∩ S.wcoord i ⁻¹' S.allowed b

theorem localPatch_open (i : ℂ) : IsOpen (S.localPatch b i) :=
  (S.wcoord_hol i).continuousOn.isOpen_inter_preimage (S.chart i).open_source
    (b.e.open_source.inter isOpen_interior)

theorem localPatch_center (i : ℂ) (h : S.LinLaw b) {x : S.Surface}
    (hx : x ∈ S.center) (hi : x ∈ (S.chart i).source) : x ∈ S.localPatch b i := by
  refine ⟨hi,?_⟩
  change S.wcoord i x ∈ S.allowed b
  rw [show S.wcoord i x = 0 from (S.chart_center hi).mp hx]
  exact ⟨b.zero,mem_interior_iff_mem_nhds.mpr h⟩

def transformed (i : ℂ) (x : S.Surface) := b.e (S.wcoord i x)

theorem transformed_hol (i : ℂ) :
    ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (S.transformed b i) (S.localPatch b i) := by
  intro x hx
  exact ((b.regular _ hx.2.1).contDiffAt.contMDiffAt.comp x
    ((S.wcoord_hol i).contMDiffAt ((S.chart i).open_source.mem_nhds hx.1))).contMDiffWithinAt

theorem transformed_zero (i : ℂ) (x : S.Surface) (hx : x ∈ S.localPatch b i) :
    S.transformed b i x = 0 ↔ x ∈ S.center :=
  (b.zero_iff hx.2.1).trans (S.chart_center hx.1).symm

theorem transformed_linear {x : S.Surface} {i j : ℂ} (hi : x ∈ S.localPatch b i)
    (hj : x ∈ S.localPatch b j) :
    S.transformed b i x = S.factor (S.chart i x) (S.chart j x) * S.transformed b j x := by
  have h₁ : b.e (S.f (S.chart i x).2) = S.μ * b.e (S.chart i x).2 :=
    interior_subset hi.2.2
  have h₂ : b.e (S.f (S.chart j x).2) = S.μ * b.e (S.chart j x).2 :=
    interior_subset hj.2.2
  unfold transformed wcoord
  rcases (S.chart_related hi.1 hj.1).2 with ⟨a,c⟩|⟨a,c⟩|⟨a,c⟩
  · rw [S.factor_level a,one_mul,c]
  · rw [S.factor_up a,c,h₂]
  · rw [S.factor_down a,c,h₁,inv_mul_cancel_left₀ S.germ.nonzero]

end Data

end
end ANNS.ChapterIV.Suspension
