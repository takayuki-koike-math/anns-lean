module

public import Oka.LocalDimensionImage
public import Oka.LocalDimensionLower

/-! Finite fibres compute the maximum local dimension even without global Hausdorff assumptions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {q d n k : ℕ}

theorem finite_analytic (a : Atlas A) (e : E.Finite) : AnalyticSubset A E := by
  apply analytic_local
  intro x
  obtain ⟨U,_,i,t,_,_⟩ := a.small_stein x ⊤ trivial
  exact ⟨U,i,(a.open_atlas U).analytic_finite (e.preimage Subtype.val_injective.injOn)⟩

theorem t₁ (a : Atlas A) : T1Space X :=
  ⟨fun x => (finite_analytic a (finite_singleton x)).closed⟩

theorem finite_zero (a : Atlas A) (e : E.Finite) : Bounded A E 0 := by
  let _ := t₁ a
  intro x _
  refine (localDim_mono A (F := {x}) (finite_isolated e x)).trans ?_
  rw [localDim_singleton a,Nat.cast_zero]

variable (a : Atlas A) (b : Atlas B) (g : Map A B f) (e : AnalyticSubset A E)
  (h : IsProperMap (fun x : E => f x.val))
  (s : ∀ y : Y, (E ∩ Fiber f y).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z)))
include a b g e h s

theorem local_finite (l : (E ∩ Fiber f y).Finite) (hx : x ∈ E) (w : f x = y) :
    localDim A E x ≤ localDim B (f '' E) y := by
  subst y
  have k := lower a b g e (remmert_separated g a b e h s) (mapsTo_image f E) hx
  have t := finite_zero a l x ⟨hx,rfl⟩
  rw [Nat.cast_zero] at t
  exact k.trans ((add_le_add_right t _).trans_eq (add_zero _))

theorem local_max (hy : y ∈ f '' E) (l : (E ∩ Fiber f y).Finite) :
    IsGreatest (localDim A E '' (E ∩ Fiber f y)) (localDim B (f '' E) y) := by
  obtain ⟨x,hx,w,k⟩ := local_image a b g e h s hy
  refine ⟨⟨x,⟨hx,w⟩,le_antisymm (local_finite a b g e h s l hx w) k⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact local_finite a b g e h s l hz.1 hz.2

theorem finite_image (l : ∀ y ∈ f '' E, (E ∩ Fiber f y).Finite) (q : ℕ) :
    Bounded B (f '' E) q ↔ Bounded A E q := by
  refine ⟨fun v x hx => ?_,image_bound a b g e h s⟩
  have k := mem_image_of_mem f hx
  exact (local_finite a b g e h s (l _ k) hx rfl).trans (v _ k)
end Oka.Grauert.LocalDimension
