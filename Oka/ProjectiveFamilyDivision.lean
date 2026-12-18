module

public import Oka.ProjectiveFamilyRegular
public import Oka.ProjectiveFamilyQuotient

/-! Division along a slice. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace


variable {U V W : Opens Total} {p : Base}

/-- At a point of the slice, subtract the value on the slice in one product chart. -/
theorem local_division (s : Coeff A.R U)
    (zero : ∀ x : U, π x.val = p → A.ev x s = 0)
    (x : Total) (hx : x ∈ U) (he : π x = p) :
    ∃ (V : Opens Total) (i : V ≤ U), x ∈ V ∧ ∃ d : Coeff A.R V,
      ρ A.R le_top (z p) * d = ρ A.R i s := by
  subst p
  let e := chartAt (ℂ × ℂ) x.val
  let F := functionOfSection totalOpen U (E := ℂ × ℂ) s
  let G := fun w => F (e.symm w)
  let d := quotient x.val.2 G
  have hG : AnalyticAt ℂ G (e x.val) :=
    in_coordinates (mem_chart_source (ℂ × ℂ) x.val)
      (holNear_section totalOpen U (E := ℂ × ℂ) s _ ⟨x,hx,rfl⟩)
  have hd : AnalyticAt ℂ d (e x.val) := quotient_analytic hG hG
  have ha : HolNear (ℂ × ℂ) (d ∘ e) x.val :=
    from_coordinates (mem_chart_source (ℂ × ℂ) x.val) hd
  let reset : Total → Total := fun y => pair (fst y) (π x)
  have hc : Continuous reset := (slice (π x)).hom.continuous.comp fst.hom.continuous
  have hr : ∀ᶠ y in 𝓝 x, reset y ∈ U :=
    (hc.tendsto x).eventually (U.isOpen.mem_nhds (show reset x ∈ U from hx))
  have hb : ∀ᶠ y in 𝓝 x, y.val ∈ e.source ∧ (reset y).val ∈ e.source := by
    have h1 := (continuous_subtypeVal.tendsto x).eventually
      (e.open_source.mem_nhds (mem_chart_source _ _))
    have h2 := ((continuous_subtypeVal.comp hc).tendsto x).eventually
      (e.open_source.mem_nhds (show (reset x).val ∈ e.source from mem_chart_source _ _))
    exact h1.and h2
  obtain ⟨P,hP,ho,hxP⟩ := mem_nhds_iff.mp ((show ∀ᶠ y in 𝓝 x, y ∈ U from
    U.isOpen.mem_nhds hx).and (hr.and (hb.and ((continuous_subtypeVal.tendsto x).eventually ha))))
  let V : Opens Total := ⟨P,ho⟩
  let i : V ≤ U := fun _ hy => (hP hy).1
  have hol : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (d ∘ e) (ambientOpen totalOpen V) := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hP hy).2.2.2.contMDiffWithinAt
  refine ⟨V,i,hxP,sectionOfFunction totalOpen V _ hol,A.ext ?_⟩
  intro y
  obtain ⟨hy,hy',⟨hs,hs'⟩,_⟩ := hP y.property
  rw [map_mul,z_value,A.res]
  change ((e y.val.val).2 - x.val.2) * d (e y.val.val) = A.ev ⟨y.val,hy⟩ s
  have er : ((e y.val.val).1,x.val.2) = e (reset y.val).val := rfl
  unfold d
  rw [quotient_eq,er]
  unfold G
  rw [e.left_inv hs,e.left_inv hs']
  have hz : F (reset y.val).val = 0 :=
    (functionOfSection_value totalOpen U (E := ℂ × ℂ) s ⟨reset y.val,hy'⟩).trans
      (zero _ rfl)
  rw [hz,sub_zero]
  exact functionOfSection_value totalOpen U (E := ℂ × ℂ) s ⟨y.val,hy⟩

end Oka.Grauert.ProjectiveFamily
