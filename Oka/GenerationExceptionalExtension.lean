module

public import Oka.GenerationPasting

/-! Specialization to the canonical Remmert reduction, including extension from a single neighbourhood of the exceptional set in the 1-convex case. -/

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
variable (a : Atlas A) (d : Convexity.Convex A)
variable {M N : SheafOfModules.{0} A.R} (hM : Coherent A.R M) (hN : Coherent A.R N)
variable (e : M ⟶ N) [Epi e] (s : Sec N ⊤)
variable (hz : AnalyticSubset A Z) (hr : Stein.Regular A Z h)

include a d

include hM hN in
theorem convex_sections :
    (∃ t : Sec M ⊤, action e ⊤ t = s) ↔
      ∀ p, Near e s (Leray.exceptionalSet A ∩ Fiber (Convexity.π A) p) := by
  have := Convexity.locally_compact d
  have := Convexity.countable d
  exact by_fibre a (Convexity.atlas d a) (Convexity.projection d a)
    (Convexity.stein d a) (Convexity.proper d) hM hN e s

include hz hr in
theorem convex_extension :
    (∃ t : A.Global, ∀ x : Z, A.val t x = h x) ↔
      ∀ p, ExtendsNear A h (Leray.exceptionalSet A ∩ Fiber (Convexity.π A) p) := by
  have := Convexity.locally_compact d
  have := Convexity.countable d
  exact extend_iff a (Convexity.atlas d a) (Convexity.projection d a)
    (Convexity.stein d a) (Convexity.proper d) hz hr

include hz hr in
theorem convex_avoid (l : Disjoint Z (Leray.exceptionalSet A)) :
    ∃ t : A.Global, ∀ x : Z, A.val t x = h x := by
  have := Convexity.locally_compact d
  have := Convexity.countable d
  exact avoid a (Convexity.atlas d a) (Convexity.projection d a)
    (Convexity.stein d a) (Convexity.proper d) hz hr l

omit d
variable (w : Leray.OneConvex A)
include w

include hM hN in
theorem exceptional_sections :
    (∃ t : Sec M ⊤, action e ⊤ t = s) ↔ Near e s (Leray.exceptionalSet A) := by
  rw [convex_sections a w.1 hM hN]
  exact (finite_paste (f := Convexity.π A) e s w.2 (Leray.exceptional_preimage a w.1).le).symm

include hz hr in
theorem exceptional_extension :
    (∃ t : A.Global, ∀ x : Z, A.val t x = h x) ↔ ExtendsNear A h (Leray.exceptionalSet A) := by
  obtain ⟨s,hs,_⟩ := quotient hz.closed hr
  rw [extension_iff hs,exceptional_sections a a.coherent (quotient_coherent a hz) _ _ w]
  exact near_iff hs
end Oka.Grauert.Generation
