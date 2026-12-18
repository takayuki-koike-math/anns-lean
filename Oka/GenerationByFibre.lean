module

public import Oka.GenerationHolomorphic

/-! A criterion for extending a regular function across a holomorphically convex space. Only the exceptional part of each fibre needs a neighbourhood extension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Remmert FibrePairs
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z K : Set X} {x : X} {U P : Opens X} {h : Z → ℂ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f) (H : IsStein B) (hf : IsProperMap f)
variable {M N : SheafOfModules.{0} A.R} (hM : Coherent A.R M) (hN : Coherent A.R N)
variable (e : M ⟶ N) [Epi e] (s : Sec N ⊤)
variable (hz : AnalyticSubset A Z) (hr : Stein.Regular A Z h)

include a b g H hf

include hM hN in
theorem by_fibre :
    (∃ t : Sec M ⊤, action e ⊤ t = s) ↔
      ∀ p, Near e s (Leray.exceptionalSet A ∩ Fiber f p) := by
  constructor
  · rintro ⟨t,rfl⟩ p
    exact ⟨⊤,fun _ _ => trivial,t,by rw [rst_id]⟩
  · intro l
    apply (global_iff (liftReduced g) a b H (properSupport_of_proper hf M) hM hN e s).mpr
    exact fun p => near_mono e (l p) (inter_subset_inter_left _
      ((monotone (subset_univ _)).trans (exceptional_subset a b g hf)))

include hz hr

theorem extend_iff :
    (∃ t : A.Global, ∀ x : Z, A.val t x = h x) ↔
      ∀ p, ExtendsNear A h (Leray.exceptionalSet A ∩ Fiber f p) := by
  obtain ⟨s,hs,_⟩ := quotient hz.closed hr
  rw [extension_iff hs,by_fibre a b g H hf a.coherent (quotient_coherent a hz)]
  exact forall_congr' fun _ => near_iff hs

theorem avoid (d : Disjoint Z (Leray.exceptionalSet A)) :
    ∃ t : A.Global, ∀ x : Z, A.val t x = h x := by
  obtain ⟨s,hs,_⟩ := quotient hz.closed hr
  apply (extension_iff hs).mpr
  apply proper_sections (liftReduced g) a b H a.coherent (quotient_coherent a hz) _ hf
  rwa [quotient_support,hz.closed.closure_eq]
end Oka.Grauert.Generation
