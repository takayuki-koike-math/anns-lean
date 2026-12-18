module

public import Oka.AnalyticRelators
public import Oka.SubspaceEquations
public import Oka.FormalLiftsGerms

/-! Relations in a finite presentation can be tested on the matrix at every stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)
variable {M p} {s : I → Sec M U} {i : V ≤ U} {t : J → Row S I V}

def PresentsAt (s : I → Sec M U) (i : V ≤ U) (t : J → Row S I V) (hp : p ∈ V) : Prop :=
  let _ := structureAt c M p
  Function.Exact (Fintype.linearCombination (stalk S p) (rows t hp))
    (combine c s (i hp))

theorem presentsAt_iff (hp : p ∈ V) :
    let _ := structureAt c M p
    PresentsAt c s i t hp ↔ LinearMap.ker (combine c s (i hp)) =
      Submodule.span (stalk S p) (Set.range (rows t hp)) := by
  let _ := structureAt c M p
  dsimp only [PresentsAt]
  rw [LinearMap.exact_iff,Fintype.range_linearCombination]

theorem relators_iff :
    Relators s i t ↔ ∀ (p : Y) (hp : p ∈ V), PresentsAt c s i t hp := by
  constructor
  · intro e x hx
    let _ := structureAt c M x
    exact (presentsAt_iff c (s := s) (i := i) (t := t) hx).mpr (presentation c e hx)
  intro e
  constructor
  · intro l
    apply FormalLifts.vanishes c
    intro x hx
    rw [← combine_germs]
    let _ := structureAt c M x
    have h : LinearMap.ker (combine c s (i hx)) = Submodule.span (stalk S x) (Set.range (rows t hx)) :=
      (presentsAt_iff c (s := s) (i := i) (t := t) hx).mp (e x hx)
    apply LinearMap.mem_ker.mp
    rw [h]
    exact Submodule.subset_span ⟨l,rfl⟩
  · intro W j a ha x hx
    let _ := structureAt c M x
    have h : combine c s (i (j hx)) (StalkRing.germ S hx ∘ a) = 0 := by
      rw [combine_germs c s (j.trans i) hx a]
      rw [show (∑ k, a k • rst M (j.trans i) (s k)) = 0 from ha,at_zero]
    obtain ⟨d,hd⟩ := ((e x (j hx)) _).mp h
    apply Restriction.unpack (t := t) j hx a
    refine ⟨d,fun u => ?_⟩
    have z := congrFun hd u
    rw [Fintype.linearCombination_apply,Finset.sum_apply] at z
    exact z
end Oka.Grauert.LocalRank
