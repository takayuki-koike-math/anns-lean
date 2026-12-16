module

public import Oka.SteinFactorSheaf

/-! Generators of the direct image of the structure sheaf. Expansions are expressed pointwise on whole inverse images. -/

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


def Generates (A : Functions X) (B : Functions Y) (f : TopCat.of X ⟶ TopCat.of Y)
    (V : Opens Y) (s : I → Coeff A.R (pre f V)) : Prop :=
  ∀ (L : Opens Y) (i : L ≤ V) (t : Coeff A.R (pre f L)) (p : Y), p ∈ L →
    ∃ (D : Opens Y) (l : D ≤ L) (_ : p ∈ D) (a : I → Coeff B.R D),
      ∀ x : pre f D, A.ev ⟨x.val,pre_le f l x.property⟩ t =
        ∑ r, B.ev ⟨f x,x.property⟩ (a r) * A.ev ⟨x.val,pre_le f (l.trans i) x.property⟩ (s r)

theorem Generates.shrink (i : L ≤ V) {s : I → Coeff A.R (pre f V)} (h : Generates A B f V s) :
    Generates A B f L (fun r => ρ A.R (pre_le f i) (s r)) := by
  intro W j t p hp
  obtain ⟨D,l,hd,a,ha⟩ := h W (j.trans i) t p hp
  exact ⟨D,l,hd,a,fun x => by simp only [A.res]; exact ha x⟩

theorem generators_of_finite (g : Map A B f) (ht : (push g.ringMap A.unit).IsFiniteType) (p : Y) :
    ∃ (V : Opens Y) (_ : p ∈ V) (I : Type) (_ : Fintype I)
      (s : I → Coeff A.R (pre f V)), Generates A B f V s := by
  obtain ⟨V,hv,I,fi,u,hu⟩ := SiteSections.getSections _ ht p
  let s : I → Coeff A.R (pre f V) := fun i => upstairs g.ringMap A.unit V (u i)
  refine ⟨V,hv,I,fi,s,?_⟩
  intro W i t y hw
  obtain ⟨D,j,r,hd,a,ha⟩ := hu W i ((upstairs g.ringMap A.unit W).symm t) y hw
  have e := congrArg (upstairs g.ringMap A.unit D) ha
  rw [map_sum] at e
  have eq : (∑ k, pull g.ringMap D (a k) * ρ A.R (pre_le f r) (s k)) =
      ρ A.R (pre_le f j) t := e
  refine ⟨D,j,hd,a,fun x => ?_⟩
  rw [← A.res (pre_le f j) x t,← eq,map_sum]
  simp only [map_mul,g.ev,A.res]

theorem generators_near [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (a : Atlas A) (b : Atlas B) (g : Map A B f) (hf : IsProperMap f) (p : Y) :
    ∃ (V : Opens Y) (_ : p ∈ V) (_ : SteinOpen B V) (I : Type) (_ : Fintype I)
      (s : I → Coeff A.R (pre f V)), Generates A B f V s := by
  obtain ⟨L,hL,I,fi,s,h⟩ := generators_of_finite g (coherent_via_iso (zeroth g.ringMap _).symm
    (proper_coherent g a b hf a.coherent 0)).1 p
  obtain ⟨V,i,hv,hV⟩ := b p L hL
  exact ⟨V,hv,hV,I,fi,_,h.shrink i⟩
end Oka.Grauert.SteinFactor
