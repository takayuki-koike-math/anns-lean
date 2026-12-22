module

public import ANNSUedaBridge.FormalDiscNilradical

/-! # ANNS IV.2.10. Finite quotients of the global section ring and all transition maps -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalDisc

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

namespace Point
variable (r : ℕ)

abbrev vanishing : Ideal (coefficients r) :=
  (Intrinsic.ideal (space r)).onOpen ⊤

theorem global_dense : DenseMap (vanishing r) (axes r) (global r).toRingHom :=
  DenseMap.of_equiv _ (map_variables r)

def quotient (n : ℕ) : Jet (vanishing r) n ≃+* Jet (marked r) n :=
  ((global_dense r).jetEquiv n).trans (jets r n)

theorem quotient_take (n : ℕ) (s : coefficients r) :
    quotient r n (Tower.take _ n s) =
      jets r n (Tower.take _ n (global r s)) := rfl

theorem quotient_formula (n : ℕ) (s : coefficients r) :
    quotient r n (Tower.take _ n s) =
      Tower.take (marked r) n ((origin (Fin r)).polynomials
        ((global r s).truncTotal (n+1))) :=
  (quotient_take r n s).trans (jets_formula r n (global r s))

theorem quotient_compat {n m : ℕ} (u : m ≤ n) (z : Jet (vanishing r) n) :
    lower (marked r) u (quotient r n z) = quotient r m (lower _ u z) := by
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact compat (convergentCompletion r (global r s)) u

def limit : coefficients r ≃+* Limit (marked r) :=
  (global r).trans (convergentCompletion r)

theorem limit_level (n : ℕ) (s : coefficients r) :
    level (marked r) n (limit r s) = quotient r n (Tower.take _ n s) := rfl

/-- The canonical map to the compatible systems of the intrinsic quotients
is bijective. Each of its components is the ordinary quotient map. -/
theorem complete : Bijective (Tower.of (vanishing r)) := by
  refine ⟨?_,?_⟩
  · intro s t h
    apply (limit r).injective
    exact Tower.ext fun n => congrArg (quotient r n)
      (congrArg (Tower.level (vanishing r) n) h)
  intro z
  let y : Limit (marked r) :=
    ⟨fun n => quotient r n (level _ n z),
      fun n m u => (quotient_compat r u _).trans (congrArg (quotient r m) (compat z u))⟩
  obtain ⟨s,hs⟩ := (limit r).surjective y
  exact ⟨s,Tower.ext fun n => (quotient r n).injective
    (congrArg (level (marked r) n) hs)⟩

end Point

end FormalDisc
end
end ANNS.ChapterIV.JetTopology
