module

public import Oka.AnalyticDimensionUnion
public import Oka.AnalyticGermRing

/-! The local dimension of an analytic subset is the dimension of the reduced germ ring of the subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {Z : Set V} {u : X → V} {v : V → X}

open scoped ENat

def vanishing (A : Functions X) (E : Set X) (p : X) : Ideal (baseStalk A p) where
  carrier := {r | ∃ f, Rep A r f ∧ ∀ᶠ z in 𝓝 p, z ∈ E → f z = 0}
  zero_mem' := ⟨0,rep_zero,Eventually.of_forall fun _ _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,u⟩ ⟨g,hg,v⟩
    refine ⟨f+g,hf.add hg,?_⟩
    filter_upwards [u,v] with z hz hw hzE
    exact (congrArg₂ (· + ·) (hz hzE) (hw hzE)).trans (zero_add _)
  smul_mem' := by
    rintro r _ ⟨f,hf,u⟩
    obtain ⟨g,hg⟩ := represents r
    refine ⟨g*f,hg.mul hf,?_⟩
    filter_upwards [u] with z hz h using mul_eq_zero_of_right _ (hz h)

theorem vanishes_iff {s : baseStalk A p} {f : X → ℂ} (r : Rep A s f) :
    s ∈ vanishing A E p ↔ ∀ᶠ z in 𝓝 p, z ∈ E → f z = 0 := by
  refine ⟨?_,fun u => ⟨f,r,u⟩⟩
  rintro ⟨g,hg,e⟩
  filter_upwards [r.eq hg,e] with z hz h' h using hz.trans (h' h)

theorem vanishing_mono (h : ∀ᶠ z in 𝓝 p, z ∈ E → z ∈ F) :
    vanishing A F p ≤ vanishing A E p := by
  rintro s ⟨f,k,v⟩
  refine ⟨f,k,?_⟩
  filter_upwards [h,v] with z u w t using w (u t)

abbrev germRing (A : Functions X) (E : Set X) (p : X) := baseStalk A p ⧸ vanishing A E p

def localDim (A : Functions X) (E : Set X) (p : X) := ringKrullDim (germRing A E p)

theorem localDim_mono (A : Functions X) (h : ∀ᶠ z in 𝓝 p, z ∈ E → z ∈ F) :
    localDim A E p ≤ localDim A F p := quotient_le (vanishing_mono h)
end Oka.Grauert.AnalyticDimension
