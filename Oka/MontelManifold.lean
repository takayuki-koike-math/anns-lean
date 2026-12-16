module

public import Oka.Montel
public import Oka.SteinManifolds

/-! Identification of the smooth compactness criterion on complex manifolds. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Montel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Metric
variable {X : Type} [TopologicalSpace X] {d : ℕ}
variable [ChartedSpace (Fin d → ℂ) X] {D : Opens X} {U : Opens D}


theorem regular_iff {g : U → ℂ} :
    regular (manifold (Fin d → ℂ) D) U g ↔ ContMDiff 𝓘(ℂ,(Fin d → ℂ)) 𝓘(ℂ) ∞ g := by
  constructor
  · rintro ⟨s,rfl⟩
    let h := functionOfSection D U (E := (Fin d → ℂ)) s
    have he : value (manifold (Fin d → ℂ) D) U s = fun p : U => h p.val.val :=
      funext fun p => (functionOfSection_value D U s p).symm
    rw [he]
    intro p
    exact contMDiffAt_subtype_iff.mpr (contMDiffAt_subtype_iff.mpr
      ((functionOfSection_holomorphic D U (E := (Fin d → ℂ)) s).contMDiffAt
        ((ambientOpen D U).isOpen.mem_nhds ⟨p.val,p.property,rfl⟩)))
  intro hg
  let j (p : U) := p.val.val
  have inj : Function.Injective j := fun _ _ e => Subtype.ext (Subtype.ext e)
  let h := Function.extend j g (fun _ => 0)
  have he : (fun p : U => h p.val.val) = g := funext fun p => inj.extend_apply _ _ _
  rw [← he] at hg
  have hs : ContMDiffOn 𝓘(ℂ,(Fin d → ℂ)) 𝓘(ℂ) ∞ h (ambientOpen D U) := by
    rintro _ ⟨x,hx,rfl⟩
    have hm : ContMDiffAt 𝓘(ℂ,(Fin d → ℂ)) 𝓘(ℂ) ∞ (fun p : D => h p.val) x :=
      (contMDiffAt_subtype_iff (x := (⟨x,hx⟩ : U))).mp (hg ⟨x,hx⟩)
    exact (contMDiffAt_subtype_iff.mp hm).contMDiffWithinAt
  exact ⟨sectionOfFunction D U h hs,he⟩

theorem smooth [IsManifold 𝓘(ℂ,(Fin d → ℂ)) ∞ X] (D : Opens X) : Smooth (manifold (Fin d → ℂ) D) := by
  intro U
  let e (p : U) := chartAt (Fin d → ℂ) p
  have hx (p : U) : p ∈ (e p).source := mem_chart_source (Fin d → ℂ) _
  let t (p : U) (z : (Fin d → ℂ)) := e p p + z
  have ht (p : U) : Continuous (t p) := continuous_const.add continuous_id
  have h0 (p : U) : t p 0 = e p p := add_zero _
  have he (p : U) : t p 0 ∈ (e p).target := (h0 p).symm ▸ (e p).map_source (hx p)
  choose r hr hs using fun p => Metric.mem_nhds_iff.mp
    ((ht p).continuousAt.preimage_mem_nhds ((e p).open_target.mem_nhds (he p)))
  let φ (p : U) := (e p).symm ∘ t p
  have hl (p : U) : φ p 0 = p := by simp only [φ,Function.comp_apply,h0,(e p).left_inv (hx p)]
  refine ⟨⟨fun _ => d,r,hr,φ,hl,?_,?_,?_,?_⟩⟩
  · intro p
    exact (e p).continuousOn_symm.comp (ht p).continuousOn (hs p)
  · intro p s h
    have h' : ∀ᶠ z in 𝓝 (0:(Fin d → ℂ)), φ p z ∈ s := h
    have hc : Tendsto (fun y => e p y - e p p) (𝓝 p) (𝓝 0) := by
      simpa [Pi.sub_def] using (((e p).continuousAt (hx p)).sub continuousAt_const
        (g := fun _ => e p p)).tendsto
    filter_upwards [hc.eventually h',(e p).open_source.mem_nhds (hx p)] with x hx' hy
    simpa only [φ,Function.comp_apply,t,add_sub_cancel,(e p).left_inv hy] using hx'
  · intro s p
    have hk : ContMDiffOn 𝓘(ℂ,(Fin d → ℂ)) 𝓘(ℂ,(Fin d → ℂ)) ∞ (e p).symm (e p).target :=
      contMDiffOn_chart_symm
    have hv := regular_iff.mp (show regular (manifold (Fin d → ℂ) D) U
      (value _ U s) from ⟨s,rfl⟩)
    have hj : ContMDiff 𝓘(ℂ,(Fin d → ℂ)) 𝓘(ℂ,(Fin d → ℂ)) ∞ (t p) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)
    exact (hv.comp_contMDiffOn (hk.comp hj.contMDiffOn (hs p))).contDiffOn.differentiableOn
      (by simp)
  · intro g hg
    apply regular_iff.mpr
    intro p
    let w (x : U) := e p x - e p p
    have hk : ContMDiffOn 𝓘(ℂ,(Fin d → ℂ)) 𝓘(ℂ,(Fin d → ℂ)) ∞ (e p) (e p).source := contMDiffOn_chart
    have hw : ContMDiffAt 𝓘(ℂ,(Fin d → ℂ)) 𝓘(ℂ,(Fin d → ℂ)) ∞ w p :=
      (hk.contMDiffAt ((e p).open_source.mem_nhds (hx p))).sub contMDiffAt_const
    have h : AnalyticAt ℂ (g ∘ φ p) (w p) := by simpa [w] using hg p
    apply (((contMDiffAt_iff_contDiffAt (n := ∞)).mpr h.contDiffAt).comp p hw).congr_of_eventuallyEq
    filter_upwards [(e p).open_source.mem_nhds (hx p)] with x hy
    simp only [φ,w,t,Function.comp_apply,add_sub_cancel,(e p).left_inv hy]

end Oka.Grauert.Montel
