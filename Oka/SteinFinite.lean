module

public import Oka.SteinFiniteCoordinates
public import Oka.SteinFactorUniversal

/-! Finite maps to Stein spaces and the Stein middle space of a proper map. -/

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

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f) (hf : IsProperMap f)

include a b g hf

theorem finite_stein (ht : FiniteOver f) (H : IsStein B) : IsStein A := by
  have hc := coherent_via_iso (zeroth g.ringMap _).symm (proper_coherent g a b hf a.coherent 0)
  have G (q : Y) := global_generators g H hc (isCompact_singleton (x := q))
  refine ⟨?_,?_,?_,global_calculus a⟩
  · intro K hk
    exact (hf.isCompact_preimage (H.convex _ (hk.image f.hom.continuous))).of_isClosed_subset
      (A.hull_closed K) (hull_maps (j := f) (A := A) (B := B) (fun t => ⟨pullGlobal g t,val_pull g t⟩))
  · intro x y hn
    by_cases e : f x = f y
    · obtain ⟨V,hV,I,fi,s,hs⟩ := G (f x)
      by_contra! he
      have h : y ∈ pre f V := hV e.symm
      apply hn
      exact congrArg Subtype.val (hs.separates ht ⟨x,hV rfl⟩ ⟨y,h⟩ e
        (fun i => by simp only [cutTuple,A.res]; exact he (s i)))
    · obtain ⟨t,d⟩ := H.separate _ _ e
      exact ⟨pullGlobal g t,by rw [val_pull,val_pull]; exact d⟩
  · intro x
    obtain ⟨V,hV,I,fi,s,hs⟩ := G (f x)
    obtain ⟨J,fj,t,U,hu,d⟩ := H.coordinates (f x)
    exact ⟨I ⊕ J,inferInstance,_,coordinates_of_rep a
      (represents g ht hs ⟨x,hV rfl⟩ (d.repr _ hu))⟩

theorem stein (H : IsStein B) : IsStein (functions a b g hf) := by
  have := hausdorff a b g hf
  have := locally_compact a b g hf
  have := second_countable a b g hf
  exact finite_stein (atlas a b g hf) b (finiteMap a b g hf)
    (proper_out hf) (finite_out a b g hf) H
end Oka.Grauert.SteinFactor
