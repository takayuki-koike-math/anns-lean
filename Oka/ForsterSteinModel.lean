module

public import Oka.ForsterSteinCriterion
public import Oka.ForsterProperEquations

/-! A global affine realization with a ring quotient and a finite set of entire equations, also for nonreduced Stein spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace StalkRing RegularSequence SteinFactor AnalyticGerm
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {d : ℕ} {U W : Opens X} {V : Opens (Coordinates.space I)}

open Coordinates

structure AffineModel (X : AnalyticSpace) (n : ℕ) where
  map : X ⟶ space (Fin n)
  closed : ClosedImmersion map
  equation : Fin (n+1) → entire (Fin n)
  vanishes : ∀ k, restriction map (equation k) = 0
  zeros : ∀ z : Fin n → ℂ, (∀ k, (equation k).val z = 0) ↔
    ∃ x : X, (map.base x).val = z

namespace AffineModel
variable {n : ℕ} (A : AffineModel X n)

def ring : (entire (Fin n) ⧸ RingHom.ker (restriction A.map)) ≃+* Coeff X.R ⊤ :=
  quotientEquiv A.map A.closed

theorem extend (s : Coeff X.R ⊤) :
    ∃ g : entire (Fin n), restriction A.map g = s ∧
      ∀ x : X, g.val (A.map.base x).val = value s x :=
  extend_entire A.map A.closed s

include A in
theorem stein : IsStein X.A :=
  stein_of_closed A.closed (euclidean_stein _)

include A in
theorem bound : ChartsLE X n := by
  simpa only [Fintype.card_fin] using charts_of_closed A.closed

end AffineModel

theorem affine_model (H : IsStein X.A) (D : ChartsLE X d) :
    Nonempty (AffineModel X (6*d+3)) := by
  obtain ⟨f,h⟩ := embedding H D
  have t := proper_equations f h.proper
  rw [Fintype.card_fin] at t
  obtain ⟨g,w,e⟩ := t
  exact ⟨⟨f,h,g,w,e⟩⟩

theorem affine_iff (X : AnalyticSpace) :
    (∃ n, Nonempty (AffineModel X n)) ↔
      HolomorphicallyConvex X ∧ SeparatesPoints X ∧ ∃ d, ChartsLE X d := by
  constructor
  · rintro ⟨n,⟨A⟩⟩
    exact ⟨((stein_iff X).mp A.stein).1,((stein_iff X).mp A.stein).2,n,A.bound⟩
  · rintro ⟨h,t,d,r⟩
    exact ⟨_,affine_model ((stein_iff X).mpr ⟨h,t⟩) r⟩
end Oka.Grauert.Forster
