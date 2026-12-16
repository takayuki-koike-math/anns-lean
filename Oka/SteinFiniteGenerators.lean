module

public import Oka.SteinFactorCriterion
public import Oka.SteinFactorFrame
public import Oka.SteinA

/-! For a finite map to a Stein base one can take global functions as local generators of the direct image. -/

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
open Stein.Open
variable {J : Type} [Fintype J] {x : X}
variable {s : I → A.Global} {t : J → A.Global}


def cutTuple (A : Functions X) (U : Opens X) (s : I → A.Global) := fun i => ρ A.R (le_top (a := U)) (s i)

theorem global_generators (g : Map A B f) [T2Space Y] [LocallyCompactSpace Y]
    [SigmaCompactSpace Y] (hb : IsStein B) (h : Coherent B.R (push g.ringMap A.unit))
    {K : Set Y} (hk : IsCompact K) :
    ∃ (V : Opens Y) (_ : K ⊆ V) (I : Type) (_ : Fintype I) (s : I → A.Global),
      Generates A B f V (cutTuple A (pre f V) s) := by
  obtain ⟨I,fi,t,V,hv,ht⟩ := hb.compact_theoremA h hk
  let j : (⊤ : Opens X) ≤ pre f ⊤ := fun _ _ => trivial
  let s : I → A.Global := fun i => ρ A.R j (upstairs g.ringMap A.unit ⊤ (t i))
  refine ⟨V,hv,I,fi,s,?_⟩
  intro L i u p hp
  obtain ⟨D,k,hd,a,ha⟩ := ht i ((upstairs g.ringMap A.unit L).symm u) p hp
  have e := congrArg (upstairs g.ringMap A.unit D) ha
  rw [map_sum] at e
  have d : (∑ r, pull g.ringMap D (a r) * ρ A.R (pre_le f le_top)
      (upstairs g.ringMap A.unit ⊤ (t r))) = ρ A.R (pre_le f k) u := e
  refine ⟨D,k,hd,a,fun x => ?_⟩
  rw [← A.res (pre_le f k) x u,← d,map_sum]
  simp only [map_mul,g.ev,A.res,cutTuple,s]
end Oka.Grauert.SteinFactor
