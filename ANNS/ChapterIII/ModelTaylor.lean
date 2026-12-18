module

public import ANNS.ChapterIII.ModelParameters

/-! # ANNS III.2.34. The maximal ideal and finite Taylor approximation on every model -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace LocalCoordinates

open Atlas

variable {Ω : Opens (H n)} {Δ : Opens (H m)}

open scoped Weierstrass
open IsLocalRing

theorem parameter_span (x : Ω) :
    maximalIdeal (LocalRing (model Ω) x) = Ideal.span (Set.range (parameter x)) := by
  let e := center x
  let : IsLocalHom e.toRingHom := IsLocalHom.of_surjective e.toRingHom e.surjective
  have hs : Ideal.map e.toRingHom (Ideal.span (Set.range (parameter x))) =
      maximalIdeal (Oka.HolGerm (H n)) := by
    rw [Ideal.map_span,← Set.range_comp,Weierstrass.maximal_eq_coordinates
      (ContinuousLinearEquiv.refl ℂ (H n))]
    exact congrArg (fun f ↦ Ideal.span (Set.range f)) (funext (center_parameter x))
  rw [← (Ideal.span (Set.range (parameter x))).comap_map_of_bijective e.toRingHom e.bijective,hs,
    maximalIdeal_comap]

theorem parameters (x : Ω) :
    FiniteTaylor.Parameters (maximalIdeal (LocalRing (model Ω) x))
      (scalar (model Ω) x) (parameter x) :=
  ⟨parameter_span x,fun s ↦ ⟨_,remove_constant (model Ω) x s⟩⟩

theorem finite_taylor (x : Ω) (s : LocalRing (model Ω) x) (k : ℕ) :
    ∃ P : MvPolynomial (Fin n) ℂ, P.totalDegree ≤ k ∧
      s - MvPolynomial.eval₂Hom (scalar (model Ω) x) (parameter x) P ∈
        maximalIdeal (LocalRing (model Ω) x) ^ (k+1) :=
  (parameters x).approx k s

end LocalCoordinates

end ANNS.ChapterIII.ComplexGeometry
