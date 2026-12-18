module

public import Oka.NormalizeFinite

/-! Finite proper projection with dense one-sheeted regular part. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {J : Type} [Fintype J] {G : I → X → ℂ}

/-- The map of underlying spaces. -/
def projection (A : Functions X) : TopCat.of (Branch A) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Branch.base,continuous_base A⟩

theorem projection_apply (w : Branch A) : projection A w = w.base := rfl

theorem finite_over (a : Atlas A) : FiniteOver (projection A) where
  finite := finite a
  closed x D e := by
    have h := shrink (p := x) D.isOpen (fun w hw => e ⟨w,hw⟩)
    obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp h
    exact ⟨⟨s,ho⟩,hx,fun w hw => hs hw w rfl⟩

theorem finite_projection (a : Atlas A) :
    IsProperMap (projection A) ∧ Function.Surjective (projection A) ∧
      FiniteOver (projection A) ∧
      (∀ w z : Branch A, projection A w = projection A z → projection A w ∈ reg A → w = z) ∧
      Dense (projection A ⁻¹' reg A) :=
  ⟨proper A,onto a,finite_over a,fun w _ => w.unique_regular,dense_lifts a⟩
end Oka.Grauert.Normalize
