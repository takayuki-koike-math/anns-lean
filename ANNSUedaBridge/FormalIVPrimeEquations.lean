module

public import ANNSUedaBridge.FormalIVTransportUniform
public import ANNSUedaBridge.FormalIVRegularPropagation

/-! # ANNS IV.2.14. Comparison of prime equations with their vanishing ideal -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Frisch
variable {R : LocRingSpC} {K : Set R.space} {x y : R.space}
variable {U V W : Opens R.space} {m n : ℕ} {I : Type}

open LocalCoordinates
variable {T : LocRingSpC} {D : Ideals T} {f : Family T} {L : Set T.space}
open Branches

theorem transfer_prime (j : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion j.val]
    (q : (D (j.val.base x)).IsPrime) : (transfer j D x).IsPrime := by
  have b : Bijective (localMap j x) := (openStalk j x).bijective
  apply Ideal.map_isPrime_of_surjective b.surjective
  intro a e
  have t : a = 0 := b.injective (RingHom.mem_ker.mp e |>.trans (map_zero _).symm)
  rw [t]
  exact Ideal.zero_mem _

theorem pull_generated (j : R ⟶ T) {O : Opens T.space} (v : ∀ y, j.val.base y ∈ O)
    (s : Fin m → Ringed.Sections T.space O)
    (e : ∀ y (hy : y ∈ O), D y = generatedAt (R := T) s hy) (x : R.space) :
    transfer j D x = generatedAt (R := R) (fun i => ClosedChart.pull j v (s i))
      (x := x) trivial := by
  rw [transfer,e _ (v x),generatedAt,Ideal.map_span,← range_comp]
  exact congrArg (fun t => Ideal.span (Set.range t))
    (funext fun i => (ClosedChart.germ_pull j v (s i) x).symm)

theorem prime_analytic {E : Ideals R} (h : IsComplexSpace R)
    (d : FiniteNear E x) (q : (E x).IsPrime)
    (s : Fin m → Ringed.Sections R.space ⊤)
    (t : E x = generatedAt (R := R) s (x := x) trivial) :
    ∃ A : Set R.space, AnalyticSubset R A ∧ Branches.Irreducible R x (setGerm R x A) ∧
      ∀ᶠ y in 𝓝 x, E y = equationsOf R A y := by
  have a := analytic_zeroSet (R := R) s
  have l : equationsOf R (ZeroSet (R := R) s) x = E x :=
    (formula_157 h s (x := x) trivial).trans (by rw [← t,q.radical])
  refine ⟨_,a,Branches.of_prime h (analytic_germ a x) ?_,
    d.eq_of_stalk (finite_equations h a x) l.symm⟩
  rw [germIdeal_eq]
  change (equationsOf R _ _).IsPrime
  rwa [l]

theorem on_presentation (j : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion j.val]
    (h : IsComplexSpace R) (d : FiniteNear D (j.val.base x))
    (q : (D (j.val.base x)).IsPrime) (p : j.val.base x ∈ L)
    (k : SemianalyticAt T L (j.val.base x)) (c : IsClosed L)
    (s : Fin m → Ringed.Sections R.space ⊤)
    (t : transfer j D x = generatedAt (R := R) s (x := x) trivial) :
    UniformAt L D (j.val.base x) := by
  obtain ⟨A,a,i,e⟩ := prime_analytic h (d.transfer j) (transfer_prime j q) s t
  exact UniformAt.descend j
    ((vanishing_uniform h a i (on_regular j h a k c) p).congr e)

end Frisch

end ANNS.ChapterIV.SteinLimit
