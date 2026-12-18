module

public import Oka.AnalyticSetsIntersectionPrimes
public import Oka.RemmertSupport

/-! Holomorphic images preserve irreducibility. Properness on an analytic subset permits separate use of Remmert's theorem on all its components. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z E K L : Set X} {P Q W : Set Y} {p : Y} {I : Type}

theorem image_irreducible (g : Map A B f) (r : Irreducible A E) : Irreducible B (f '' E) := by
  refine ⟨r.1.image f,?_⟩
  intro P Q a t k
  have i : E ⊆ f ⁻¹' P ∪ f ⁻¹' Q := fun x hx => k ⟨x,hx,rfl⟩
  exact (r.2 _ _ (analytic_preimage g a) (analytic_preimage g t) i).imp
    image_subset_iff.mpr image_subset_iff.mpr

variable (g : Map A B f) (a : Atlas A) (b : Atlas B)
variable (h : AnalyticSubset A E) (hf : IsProperMap (fun x : E => f x.val))
include h hf

theorem proper [T2Space Y] [LocallyCompactSpace Y] (i : Z ⊆ E) (aZ : IsClosed Z) : IsProperMap (fun x : Z => f x.val) := by
  have u := Remmert.support_proper (f := f) A h.closed hf
  have t : ProperSupport f (Remmert.QuotientSheaf A Z) := by
    apply u.mono
    rw [Remmert.quotient_support,Remmert.quotient_support,aZ.closure_eq,h.closed.closure_eq]
    exact i
  unfold ProperSupport at t
  rwa [Remmert.quotient_support,aZ.closure_eq] at t

theorem precompact (k : IsCompact P) : IsCompact (E ∩ f ⁻¹' P) := by
  have t := (Remmert.support_proper (f := f) A h.closed hf).compact k
  rwa [Remmert.quotient_support,h.closed.closure_eq] at t

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
include g a b in
theorem image_part (k : Z ∈ parts A E) : f '' Z ∈ parts B (f '' E) :=
  ⟨remmert_on_subset g a b k.1 (proper h hf k.2.2 k.1.closed),
    image_irreducible g k.2.1,Set.image_mono k.2.2⟩
end Oka.Grauert.Components
