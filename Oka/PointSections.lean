module

public import Oka.LocalGeneration

/-! Finite type module sheaves over a point have finite-dimensional spaces of sections when the scalars are complex. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Serre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable [Subsingleton Y] [Nonempty Y] {N : SheafOfModules.{0} S}



omit [Nonempty Y] in
theorem eq_top {U : Opens Y} {p : Y} (h : p ∈ U) : U = ⊤ := by
  apply top_unique
  intro x _
  exact Subsingleton.elim p x ▸ h

theorem onto_sections {L : SheafOfModules.{0} S} (a : L ⟶ N)
    (h : ∀ s : Sec N ⊤, lifts a s) : Function.Surjective (action a ⊤) := by
  intro x
  obtain ⟨p⟩ := ‹Nonempty Y›
  obtain ⟨W,k,hw,t,ht⟩ := h x p trivial
  have hw' := eq_top hw
  subst W
  exact ⟨t,ht.trans (rst_id _ _)⟩

theorem finite_sections (h : N.IsFiniteType)
    (c : ℂ →+* Coeff S ⊤) (hc : Function.Surjective c) :
    let _ := Module.compHom (Sec N ⊤) c
    FiniteDimensional ℂ (Sec N ⊤) := by
  let _ := Module.compHom (Sec N ⊤) c
  obtain ⟨p⟩ := ‹Nonempty Y›
  obtain ⟨V,hv,I,fi,g,hg⟩ := Thickening.generating h p
  have hv' := eq_top hv
  subst V
  have e : Submodule.span ℂ (range g) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨T,k,ht,b,hb⟩ := hg.expand le_rfl x p trivial
    have ht' := eq_top ht
    subst T
    simp only [rst_id] at hb
    choose a ha using fun i => hc (b i)
    refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨a,?_⟩
    change (∑ i, c (a i) • g i) = x
    simp only [ha,hb]
  exact Module.Finite.of_fg_top (e ▸ Submodule.fg_span (R := ℂ) (finite_range g))

end Oka.Grauert.Serre
