module

public import ANNS.ChapterIII.PrincipalPointPowers

/-! # ANNS III.2.71–72. Reductions of powers of the maximal ideal under extension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
open Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.VanishingOrder IsLocalRing ComplexTangent
open PointBlowup
open QuotientCoherence (germAt)
open scoped ENat nonZeroDivisors
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {n m k : ℕ} {I : DefiningIdeal R} {J : DefiningIdeal M.object}

/-- The reduction equality after multiplication by a power of the maximal ideal.
The exponent r need not be a multiple of m. -/
def ReducesPower {A : Type} [CommRing A] [IsLocalRing A] (Q : Ideal A) (m : ℕ) : Prop :=
  Q ≤ maximalIdeal A ^ m ∧ ∃ r : ℕ, maximalIdeal A ^ (m+r) ≤ Q * maximalIdeal A ^ r

section
variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] {Q : Ideal A}

theorem reduces_of_eq (he : Q = maximalIdeal A ^ m) : ReducesPower Q m :=
  ⟨he.le,0,by rw [he,pow_add]⟩

theorem map_bounds (h : ReducesPower Q m) (f : A →+* B) :
    Ideal.map f Q ≤ Ideal.map f (maximalIdeal A) ^ m ∧
    ∃ r : ℕ, Ideal.map f (maximalIdeal A) ^ (m+r) ≤ Ideal.map f Q * Ideal.map f (maximalIdeal A) ^ r := by
  obtain ⟨u,r,v⟩ := h
  have a := Ideal.map_mono (f := f) u
  have b := Ideal.map_mono (f := f) v
  rw [Ideal.map_pow] at a
  rw [Ideal.map_pow,Ideal.map_mul,Ideal.map_pow] at b
  exact ⟨a,r,b⟩

theorem ReducesPower.map [IsLocalRing B] (h : ReducesPower Q m) (f : A →+* B)
    (hf : Function.Surjective f) : ReducesPower (Ideal.map f Q) m := by
  have e := map_bounds h f
  rw [map_maximalIdeal_of_surjective f hf] at e
  exact e

theorem equality_of_principal [IsDomain B] {P D : Ideal B}
    (hp : P.IsPrincipal) (hn : P ≠ ⊥) (a : D ≤ P ^ m)
    (b : ∃ r : ℕ, P ^ (m+r) ≤ D * P ^ r) : D = P ^ m := by
  obtain ⟨r,hr⟩ := b
  obtain ⟨z,hz⟩ := (Submodule.isPrincipal_iff _).mp hp
  change P = Ideal.span {z} at hz
  have hnz : z ≠ 0 := fun e => hn (hz.trans (Ideal.span_singleton_eq_bot.mpr e))
  rw [pow_add,show P ^ r = Ideal.span {z ^ r} by rw [hz,Ideal.span_singleton_pow]] at hr
  apply le_antisymm a
  intro w hw
  obtain ⟨u,hu,he⟩ := Ideal.mem_mul_span_singleton.mp
    (hr (Ideal.mem_mul_span_singleton.mpr ⟨w,hw,rfl⟩))
  exact mul_right_cancel₀ (pow_ne_zero r hnz) he ▸ hu

end

theorem ReducesPower.open_pull {x : T.space} {i : T ⟶ R}
    [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : ReducesPower (I.atPoint (i.val.base x)) m) :
    ReducesPower ((extendIdeal i I).atPoint x) m := by
  rw [extended_stalk]
  exact a.map (Pullback.sharp i x) (openStalk i x).surjective

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
