module

public import Oka.CuspSections

/-! The weakly holomorphic sheaf of the cusp is the finite direct image from its normalization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cusp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Third Second FiniteMap Intrinsic Transfer SiteSections AnalyticSheaf
local notation "𝒪" => structureOn (ℂ × ℂ) curve
local notation "ℙ" => finite.subspaceRing
local notation "M" => weakHolomorphic (ℂ × ℂ) curve
local notation "𝒮" => regularLocus (ℂ × ℂ) curve
variable {U : Opens curve}

theorem restrict_surjective : Function.Surjective (restrictSection (U := U)) := by
  intro s
  obtain ⟨f,hf,he⟩ := lift_exists s
  exact ⟨scalar ℂ line (pre finite.map U) f (fun t => holNear_analytic.mpr (hf t)),
    eval_ext (ℂ × ℂ) curve (𝒮) (regular_subset _ _) _ _ he⟩

theorem restrict_injective : Function.Injective (restrictSection (U := U)) := by
  intro s t he
  apply scalar_ext ℂ line (U := pre finite.map U)
  obtain ⟨f,hf⟩ := hol_line s
  obtain ⟨g,hg⟩ := hol_line t
  intro u
  rw [(hf u).2,(hg u).2]
  have hne (w : pre finite.map U) (hn : w.val.val ≠ 0) : f w.val.val = g w.val.val := by
    let x : U := ⟨point w.val.val,w.property⟩
    have hx : x.val.val ∈ (𝒮) := by
      change param w.val.val ∈ smooth curve
      rw [smooth_eq]
      exact ⟨param_mem _,pow_ne_zero 2 hn⟩
    have hw : overPoint x = w := Subtype.ext (Subtype.ext (left _))
    have ev : scalarValue ℂ line (overPoint x) s = scalarValue ℂ line (overPoint x) t :=
      congrArg (evalAt (ℂ × ℂ) curve (𝒮) (regular_subset _ _) x ⟨hx⟩) he
    rw [hw,(hf w).2,(hg w).2] at ev
    exact ev
  by_cases hu : u.val.val = 0
  · apply dense_value (S := {(0 : ℂ)}ᶜ) _ (hf u).1.continuousAt (hg u).1.continuousAt
    · filter_upwards [relative_near (U := pre finite.map U) u.property] with v hv hn
      exact hne ⟨⟨v,mem_univ _⟩,hv (mem_univ _)⟩ hn
    · rw [hu]
      intro h
      obtain ⟨v,hv,hv'⟩ := ((h.filter_mono
        (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))).and self_mem_nhdsWithin).exists
      exact hv hv'
  exact hne u hu

def comparison : (ℙ) ⟶ (M) where
  val := {
    app := fun W => ModuleCat.ofHom (X := (ℙ).val.obj W) (Y := (M).val.obj W) {
      toFun := restrictSection
      map_add' _ _ := rfl
      map_smul' := by
        intro r s
        apply eval_ext (ℂ × ℂ) curve (𝒮) (regular_subset _ _)
        intro x hx
        let y : W.unop := ⟨point (ratio x.val.val),(overPoint x).property⟩
        have e : y = x := Subtype.ext (Subtype.ext (right x.val.property))
        change scalarValue (ℂ × ℂ) curve y r * scalarValue ℂ line (overPoint x) s =
          scalarValue (ℂ × ℂ) curve x r * scalarValue ℂ line (overPoint x) s
        rw [e] }
    naturality := by intro V W i; ext s; rfl }

theorem comparison_iso : IsIso comparison := by
  have hmo : Mono comparison := by
    apply (SheafOfModules.forget (𝒪)).mono_of_mono_map
    apply PresheafOfModules.mono_of_injective
    intro U
    exact restrict_injective (U := U.unop)
  have hep : Epi comparison := by
    apply epi_of_lifts
    intro U s x hx
    obtain ⟨t,ht⟩ := restrict_surjective (U := U) s
    exact ⟨U,le_rfl,hx,t,ht.trans (rst_id (M) s).symm⟩
  exact isIso_of_mono_of_epi comparison

/-- An isomorphism of actual sheaves of modules over the singular curve. -/
def normalizationIso : (ℙ) ≅ (M) := by
  have := comparison_iso
  exact asIso comparison

end Oka.Cusp
