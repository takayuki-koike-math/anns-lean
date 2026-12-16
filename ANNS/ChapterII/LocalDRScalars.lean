module

public import ANNS.ChapterII.LocalDRSheaf
public import ANNS.ChapterII.CompactSmoothTermComparison

/-! # ANNS II.3.65–66. Extending smooth scalar germs and restricting locally constant scalars. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open Filter Topology

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}

abbrev smooth (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : TopCat.{0})
    [ChartedSpace E X] := smoothFunctions 𝓘(ℝ,E) X

abbrev Coeff (X : TopCat.{0}) := (localValues X (⊤ : Subring ℂ)).sheaf

abbrev Realizes (f : (smooth E X).ring U) (g : (smooth E X).ring ⊤)
    (i : V ≤ U) : Prop :=
  ∀ x : V, g.val ⟨x.val,trivial⟩ = f.val ⟨x.val,i x.property⟩

def glob (g : (smooth E X).ring ⊤) (x : X) : ℂ := g.val ⟨x,trivial⟩

theorem glob_smooth (g : (smooth E X).ring ⊤) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (glob g) := by
  intro x
  obtain ⟨V,hx,i,f,hf⟩ := (show (smooth E X).represents.sheafify.pred g.val from g.property)
    (⟨x,trivial⟩ : (⊤ : Opens X))
  have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ f x := (hf ⟨x,hx⟩).1
  apply h.congr_of_eventuallyEq
  filter_upwards [V.isOpen.mem_nhds hx] with y hy
  exact (hf ⟨y,hy⟩).2.symm

def constant (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : TopCat.{0})
    [ChartedSpace E X] (z : ℂ) : (smooth E X).ring ⊤ :=
  (smooth E X).sectionOf (fun _ ↦ z) (fun _ ↦ contMDiffAt_const)

theorem local_scalar (c : (localValues X ⊤).ring U) (x : U) :
    ∃ (V : Opens X) (_ : x.val ∈ V) (i : V ≤ U), ∀ y : V,
      c.val ⟨y.val,i y.property⟩ = c.val x := by
  obtain ⟨V,hx,i,f,hf⟩ :=
    (show (localValues X ⊤).represents.sheafify.pred c.val from c.property) x
  have e : ∀ᶠ y in nhds x.val, f y = f x.val := (hf ⟨x.val,hx⟩).1.2
  obtain ⟨W,hw,ho,hxw⟩ := mem_nhds_iff.mp e
  refine ⟨V ⊓ ⟨W,ho⟩,⟨hx,hxw⟩,inf_le_left.trans i.le,fun y ↦ ?_⟩
  exact (hf ⟨y.val,y.property.1⟩).2.symm.trans ((hw y.property.2).trans (hf ⟨x.val,hx⟩).2)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

theorem realize_near (f : (smooth E X).ring U) (x : U) :
    ∃ (V : Opens X) (_ : x.val ∈ V) (i : V ≤ U) (g : (smooth E X).ring ⊤), Realizes f g i := by
  have h := (example_3_64_smooth 𝓘(ℝ,E) X (Regular _)).2.1
  obtain ⟨g,V,hV,i,he⟩ := h {x.val} isClosed_singleton U (Set.singleton_subset_iff.mpr x.property) f
  have eq : (smooth E X).restrict i f =
      (smooth E X).restrict (homOfLE (le_top : V ≤ ⊤)) g := he
  exact ⟨V,hV rfl,i.le,g,fun y ↦ congrArg (fun a : (smooth E X).ring V ↦ a.val y) eq.symm⟩

end ANNS.ChapterII.LocalDeRham
