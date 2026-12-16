module

public import Oka.ProductCoordinates

/-! The local predicate of holomorphic functions in two independent groups of possibly singular coordinates. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cartesian
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Stein.Open
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {U : Opens X} {V : Opens Y} {W : Opens (X × Y)}
variable (A B)


abbrev pair (s : X → I → ℂ) (t : Y → J → ℂ) (x : X × Y) := (s x.1,t x.2)

def Regular (f : W → ℂ) : Prop :=
  ∀ x : W, ∀ {I J : Type} [Fintype I] [Fintype J] {s : X → I → ℂ} {t : Y → J → ℂ},
    Test A x.val.1 s → Test B x.val.2 t →
      ∃ g : (I → ℂ) × (J → ℂ) → ℂ, AnalyticAt ℂ g (pair s t x) ∧
        ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ W, f ⟨y,hy⟩ = g (pair s t y)

def localPredicate : TopCat.LocalPredicate (X := TopCat.of (X × Y)) (fun _ => ℂ) where
  pred := Regular A B
  res := by
    intro U V i f hf x I J fI fJ s t hs ht
    obtain ⟨g,hg,e⟩ := hf ⟨x.val,i.le x.property⟩ hs ht
    refine ⟨g,hg,?_⟩
    filter_upwards [e] with y hy hu
    exact hy (i.le hu)
  locality := by
    intro U f hf x I J fI fJ s t hs ht
    obtain ⟨V,hv,i,h⟩ := hf x
    obtain ⟨g,hg,e⟩ := h ⟨x.val,hv⟩ hs ht
    refine ⟨g,hg,?_⟩
    filter_upwards [e,V.isOpen.mem_nhds hv] with y hy hV hu
    exact hy hV

def functions (W : Opens (X × Y)) : Subring (W → ℂ) where
  carrier := {f | Regular A B f}
  zero_mem' := by
    intro x I J fI fJ s t hs ht
    exact ⟨fun _ => 0,analyticAt_const,Eventually.of_forall fun _ _ => rfl⟩
  one_mem' := by
    intro x I J fI fJ s t hs ht
    exact ⟨fun _ => 1,analyticAt_const,Eventually.of_forall fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg x I J fI fJ s t hs ht
    obtain ⟨u,hu,he⟩ := hf x hs ht
    obtain ⟨v,hv,hk⟩ := hg x hs ht
    refine ⟨fun y => u y + v y,hu.add hv,?_⟩
    filter_upwards [he,hk] with y h h' hy
    exact congrArg₂ (· + ·) (h hy) (h' hy)
  mul_mem' := by
    intro f g hf hg x I J fI fJ s t hs ht
    obtain ⟨u,hu,he⟩ := hf x hs ht
    obtain ⟨v,hv,hk⟩ := hg x hs ht
    refine ⟨fun y => u y * v y,hu.mul hv,?_⟩
    filter_upwards [he,hk] with y h h' hy
    exact congrArg₂ (· * ·) (h hy) (h' hy)
  neg_mem' := by
    intro f hf x I J fI fJ s t hs ht
    obtain ⟨u,hu,he⟩ := hf x hs ht
    refine ⟨fun y => -u y,hu.neg,?_⟩
    filter_upwards [he] with y h hy
    exact congrArg Neg.neg (h hy)

end Oka.Grauert.Cartesian
