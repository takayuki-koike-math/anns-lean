module

public import ANNS.ChapterIII.AnalyticGermPeak
public import ANNS.ChapterIII.PshSpaceOn

/-! # ANNS III.2.90–91. The local maximum principle for every ambient-extension germ and constancy on compact connected spaces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Space

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent TopologicalSpace CategoryTheory
open Oka.Stein Oka.Grauert Oka.Transfer

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Functions X} {B : Functions Y} {C : Functions Z} {x : X} {y : Y}
    {n m k : ℕ} {D : Type} {u : X → D} {U V : Opens X} {f : TopCat.of X ⟶ TopCat.of Y}

variable {v : X → WithBot ℝ} {W : Set X}

theorem PshAt.local_maximum (h : PshAt A v x) (hm : IsLocalMax v x) :
    ∀ᶠ y in 𝓝 x,v y = v x := by
  obtain ⟨a,S,g,ho,hx,hg,he⟩ := h
  have he' : v x = g (a.j x) := he.eq_of_nhds
  have hb : ∀ᶠ z in 𝓝 (a.j x),z ∈ a.range → g z ≤ g (a.j x) := by
    filter_upwards [a.neighborhood (he.and (show ∀ᶠ y in 𝓝 x,v y ≤ v x from hm))]
      with z hz
    rintro ⟨y,hy,rfl⟩
    obtain ⟨h₁,h₂⟩ := hz y hy rfl
    exact h₁.symm.trans_le (h₂.trans_eq he')
  have hp := Maximum.analytic_germ (a.analytic _ a.center) ho hx hg hb
  filter_upwards [he,a.base.isOpen.mem_nhds a.mem,a.continuousAt.eventually hp]
    with y hy hy' ht
  exact hy.trans ((ht (mem_image_of_mem _ hy')).trans he'.symm)

theorem PshOn.maximum (h : PshOn A v W) (ho : IsOpen W) (hc : IsPreconnected W)
    {M : WithBot ℝ} (hm : ∀ y ∈ W,v y ≤ M) (hx : x ∈ W) (he : v x = M) :
    ∀ y ∈ W,v y = M := by
  refine ComplexGeometry.Atlas.propagate_peak hc (fun y hy ↦ PshAt.upper (h y hy)) ?_ hm hx he
  intro y hy he'
  have h' : IsLocalMax v y := by
    filter_upwards [ho.mem_nhds hy] with z hz
    exact (hm z hz).trans_eq he'.symm
  exact (PshAt.local_maximum (h y hy) h').mono fun _ hz ↦ hz.trans he'

theorem PshOn.compact_constant [CompactSpace X] [ConnectedSpace X] (h : PshOn A v univ) :
    ∃ M : WithBot ℝ,∀ y,v y = M := by
  obtain ⟨p,hp,hm⟩ := (PshOn.upper h).exists_isMaxOn univ_nonempty isCompact_univ
  exact ⟨v p,fun y ↦ PshOn.maximum h isOpen_univ isPreconnected_univ
    (fun _ hy ↦ hm hy) hp rfl y trivial⟩

end ANNS.ChapterIII.Plurisubharmonic.Space
