module

public import Oka.SteinFactorStein

/-! Local Stein models for the quotient by connected fibres, obtained without an atlas hypothesis on the middle space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]
variable {j : TopCat.of X ⟶ TopCat.of W} {k : TopCat.of W ⟶ TopCat.of Y}
variable {P Q : Opens W} {w : W}
variable {s : I → C.Global}
open Locality
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (u : Map A C j) (v : Map C B k)
variable (h : FullPull A C j) (hj : IsProperMap j) (hk : IsProperMap k)
variable [T2Space W] [LocallyCompactSpace W] [SecondCountableTopology W]
variable (e : FiniteOver k)


include a b u v h hj hk e

theorem stein_near (p : Y) :
    ∃ V : Opens Y, p ∈ V ∧ SteinOpen B V ∧ SteinOpen C (pre k V) := by
  obtain ⟨V,hv,hV,I,fi,s,hs⟩ :=
    generators_near a b (u.comp v) (hk.comp hj) p
  obtain ⟨t,ht⟩ := h.generators (k := k) u hs
  have d := ht.frame e
  let _ := V.isOpen.locallyCompactSpace
  let _ := (pre j (pre k V)).isOpen.locallyCompactSpace
  refine ⟨V,hv,hV,?_⟩
  exact stein_of_frame (sub_atlas a (pre j (pre k V))) (sub_atlas b V)
    (sub_map u (pre k V)) (sub_map v V) (h.sub (pre k V))
    (sub_proper hj _) (sub_proper hk _) hV d

theorem atlas_of_full : Atlas C := by
  apply atlas_of_cover
  intro w
  obtain ⟨V,hv,_,hV⟩ := stein_near a b u v h hj hk e (k w)
  exact ⟨pre k V,hv,hV⟩
end Oka.Grauert.SteinFactor
