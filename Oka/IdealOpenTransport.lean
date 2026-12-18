module

public import Oka.IdealOpenEquations

/-! Transport of quotient presentations across open sets using semilinear isomorphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect FlatFamily
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {V W : Opens Y} (U : Opens Y) (z : U)
variable {I J : Type}
variable {P Q : Ideals S}

variable {L K : SheafOfModules.{0} (Open.ring U S)}
variable (s : G (subScalars U c) L z ≃ₗ[ℂ] G c M z.val)
variable (hs : ∀ a x, s (act a x) = act (StalkRing.fromOpen S U z a) (s x))

include D hs in
theorem part_open (P : Ideals S) (x : G (subScalars U c) L z) :
    x ∈ part (subScalars U c) (inside U P) L z ↔ s x ∈ part c P M z.val := by
  let _ := StalkRing.ring (openThick D U) z
  let _ := StalkRing.ring D z.val
  let _ := structureAt (subScalars U c) L z
  let _ := structureAt c M z.val
  have e := Tower.mem_transport (inside U P z) (P z.val) (StalkRing.fromOpen S U z) s
    (inside_map U z P) hs 1 x
  rw [Tower.powPiece,Tower.powPiece,pow_one,pow_one] at e
  exact e

variable (v : M ⟶ N) (w : L ⟶ K) (t : G (subScalars U c) K z ≃ₗ[ℂ] G c N z.val)
variable (e : ∀ x, t (morph (subScalars U c) z w x) = morph c z.val v (s x))

include D hs e

theorem kernel_open (P : Ideals S) (x : G (subScalars U c) L z) :
    (morph (subScalars U c) z w x = 0 ↔ x ∈ part (subScalars U c) (inside U P) L z) ↔
      (morph c z.val v (s x) = 0 ↔ s x ∈ part c P M z.val) := by
  rw [part_open D c U z s hs,← e,map_eq_zero_iff _ t.injective]

theorem at_open (P : Ideals S) :
    At (subScalars U c) (inside U P) w z ↔ At c P v z.val := by
  constructor
  · rintro ⟨h,k⟩
    constructor
    · intro y
      obtain ⟨y,rfl⟩ := t.surjective y
      obtain ⟨x,rfl⟩ := h y
      exact ⟨s x,(e x).symm⟩
    intro x
    obtain ⟨x,rfl⟩ := s.surjective x
    exact (kernel_open D c U z s hs v w t e P x).mp (k x)
  rintro ⟨h,k⟩
  refine ⟨?_,fun x => (kernel_open D c U z s hs v w t e P x).mpr (k _)⟩
  intro y
  obtain ⟨x,hx⟩ := h (t y)
  obtain ⟨x,rfl⟩ := s.surjective x
  exact ⟨x,t.injective ((e x).trans hx)⟩
end Oka.Grauert.IdealFamily
