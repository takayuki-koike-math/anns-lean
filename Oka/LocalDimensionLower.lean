module

public import Oka.LocalDimensionAnalytic
public import Oka.LocalDimensionRestriction
public import Oka.AnalyticDimensionMap

/-! The local dimension inequality for arbitrary analytic atlases, via two small open charts. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {q d n k : ℕ}

theorem lower_small [T2Space Y] [SecondCountableTopology Y] (a : Atlas A) (b : Atlas B)
    (g : Map A B f) (h : AnalyticSubset A E) (l : AnalyticSubset B D)
    (i : MapsTo f E D) (hx : x ∈ E) :
    localDim A E x ≤ localDim B D (f x) + localDim A (E ∩ Fiber f (f x)) x := by
  obtain ⟨U,_,r,t,s,_⟩ := a.small_stein x ⊤ trivial
  let _ := (a.open_atlas U).locallyCompact
  let _ := b.locallyCompact
  let z : U := ⟨x,r⟩
  have j : MapsTo (inclusion U ≫ f) (Subtype.val ⁻¹' E) D := fun _ w => i w
  have k := AnalyticDimension.dimension_le (a.open_atlas U) b
    ((OpenExcision.hol A U).comp g) (analytic_open h U) l (p := z) hx j
  have e : Subtype.val ⁻¹' E ∩ Fiber (inclusion U ≫ f) ((inclusion U ≫ f) z) =
      Subtype.val ⁻¹' (E ∩ Fiber f (f x)) := rfl
  rw [e,localDim_restrict,localDim_restrict] at k
  exact k

theorem lower (a : Atlas A) (b : Atlas B) (g : Map A B f)
    (h : AnalyticSubset A E) (l : AnalyticSubset B D)
    (i : MapsTo f E D) (hx : x ∈ E) :
    localDim A E x ≤ localDim B D (f x) + localDim A (E ∩ Fiber f (f x)) x := by
  obtain ⟨V,_,v,t,s,_⟩ := b.small_stein (f x) ⊤ trivial
  let z : pre f V := ⟨x,v⟩
  have k := lower_small (a.open_atlas _) (b.open_atlas V) (sub_map g V)
    (analytic_open h _) (analytic_open l _) (fun _ w => i w) (x := z) hx
  rw [fibre_target,localDim_restrict,localDim_restrict,localDim_restrict] at k
  exact k

theorem bounded_map (a : Atlas A) (b : Atlas B) (g : Map A B f)
    (h : AnalyticSubset A E) (l : AnalyticSubset B D) (i : MapsTo f E D)
    (v : Bounded B D n) (k : ∀ y ∈ D, Bounded A (E ∩ Fiber f y) q) :
    Bounded A E (n+q) := by
  intro x hx
  rw [Nat.cast_add]
  exact (lower a b g h l i hx).trans (add_le_add (v _ (i hx)) (k _ (i hx) x ⟨hx,rfl⟩))
end Oka.Grauert.LocalDimension
