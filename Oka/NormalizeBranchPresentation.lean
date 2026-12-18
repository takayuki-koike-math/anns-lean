module

public import Oka.NormalizeGraphGerms

/-! An actual reduced analytic presentation of the space lying over a model. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

variable [T2Space X] [LocallyCompactSpace X]

/-- A local presentation with its actual sheaf of functions. -/
theorem presentation [FiniteDimensional ℂ V] (a : Atlas A)
    (h : ∀ x : U, Param A Z u v x) (t : ∀ x : U, Frame A G x) :
    Presentation (onOpen (functions A) (pre (projection A) U)) (chartMap A U u G) where
  embedding := chart_embedding h t
  analytic y := image_analytic h t y a
  pull D g hg := by
    apply Normalize.glue (f := (g ∘ coordinates u G) ∘ Subtype.val)
    exact fun x hx => hol_onOpen.mpr (pull_coordinates (w := x.val) h t a x.property (hg x hx))
  localRep x D hx s := by
    have e : x.val ∈ Stein.Open.up (pre (projection A) U) D := (Stein.Open.up_mem _ x).mpr hx
    obtain ⟨g,hg,j⟩ := (hol_coordinates (w := x.val) h t a x.property).mp
      (sectionFn_hol (A := functions A) s e)
    refine ⟨g,hg,?_⟩
    filter_upwards [(continuous_subtypeVal.tendsto x).eventually j] with y hy r
    exact (sectionFn_apply (A := functions A) s ((Stein.Open.up_mem _ y).mpr r)).symm.trans hy
end Oka.Grauert.Normalize
