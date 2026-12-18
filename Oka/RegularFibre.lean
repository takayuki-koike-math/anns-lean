module

public import Oka.RegularSpecialization

/-! Cohomology and base change at a complete intersection fibre, with the adjacent local freeness criterion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {z w : Coeff S ⊤} {l m : List (Coeff S ⊤)}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (d : ℂ →+* Coeff R ⊤) (e : Spans D p l) (hp : Only D l p)

include a b hf hM

theorem change_iff (h : Along u M p d l) :
    Function.Bijective (specialization u M q c p a e hp) ↔
      Function.Surjective (specialization u M q c p a e hp) := by
  rw [specialization_bijective,specialization_onto]
  exact compare_iff u M q c p a b hf hM
    (resolves_along u M c p d hf hM h) (vanishes D p e)

variable (r : BaseRegular D p l) (k : FlatAlong u M p d)
include r k

theorem base_change (h : Function.Surjective (specialization u M q c p a e hp)) :
    Function.Bijective (specialization u M q c p a e hp) :=
  (change_iff u M q c p a b hf hM d e hp (along_flat u M p d k r)).mpr h

theorem free_iff_change
    (t : Function.Surjective (specialization u M (q+1) c p a e hp)) :
    (∃ n, LocalRank.FreeNear (Parameter.image u M (q+1)) p n) ↔
      Function.Bijective (specialization u M q c p a e hp) := by
  rw [specialization_bijective]
  exact locally_free_iff u M q c p a b hf hM
    (resolves_flat u M c p d hf hM k r) e r ((specialization_onto u M _ c p a e hp).mp t)

theorem simultaneous :
    (∀ i, ∃ n, LocalRank.FreeNear (Parameter.image u M i) p n) ↔
      ∀ i, Function.Surjective (specialization u M i c p a e hp) :=
  (all_degrees u M c p a b hf hM (resolves_flat u M c p d hf hM k r) e r).trans
    (forall_congr' fun i => (specialization_onto u M i c p a e hp).symm)

theorem dimension (h : Function.Surjective (specialization u M q c p a e hp)) :
    Module.finrank ℂ (onLevel u M q c p l 1) =
      LocalRank.size D c (Parameter.image u M q) p :=
  (LinearEquiv.ofBijective _ (base_change u M q c p a b hf hM d e hp r k h)).finrank_eq.symm

theorem free_rank (hc : (D.map ⊤).comp c = b.scalars)
    (t : Function.Surjective (specialization u M q c p a e hp))
    (s : ∀ i, q = i+1 → Function.Surjective (specialization u M i c p a e hp)) :
    LocalRank.FreeNear (Parameter.image u M q) p (Module.finrank ℂ (onLevel u M q c p l 1)) := by
  rw [dimension u M q c p a b hf hM d e hp r k t]
  obtain ⟨n,hn⟩ := locally_free_of_onto u M q c p a b hf hM
    (resolves_flat u M c p d hf hM k r) e ((specialization_onto u M _ c p a e hp).mp t)
    (fun i h => (specialization_onto u M i c p a e hp).mp (s i h))
  rwa [LocalRank.size_of_near D c _ p b hc hn]
end Oka.Grauert.RegularSequence
