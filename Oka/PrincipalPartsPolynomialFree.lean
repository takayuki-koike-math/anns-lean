module

public import Oka.PrincipalPartsPolynomialOrder
public import Oka.PrincipalPartsFibreFree

/-! Freeness detected by equality of polynomials with the correct number of generators. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension HilbertSamuel
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}
variable {H : X → ℕ → ℕ} {K E : Set X}

def Proportional (b c : ℕ → ℕ) : Prop :=
  poly b = Polynomial.C (b 0 : ℚ) * poly c

theorem proportional_of_growth {b c : ℕ → ℕ} (h : Law c (poly c))
    (e : ∀ n, MaximalGrowth b c n) : Proportional b c := by
  apply Law.eq
  filter_upwards [h] with n l
  rw [Polynomial.eval_mul,Polynomial.eval_C,l,← Nat.cast_mul]
  exact congrArg Nat.cast (e n).symm

theorem growth_of_proportional {b c : ℕ → ℕ} (p : Law b (poly b)) (h : Law c (poly c))
    (l : Proportional b c) : ∀ k, ∃ n ≥ k, MaximalGrowth b c n := by
  intro k
  obtain ⟨n,v,t,u⟩ := ((eventually_ge_atTop k).and (Eventually.and p h)).exists
  rw [show poly b = _ from l,Polynomial.eval_mul,Polynomial.eval_C,u,← Nat.cast_mul] at t
  exact ⟨n,v,Nat.cast_injective t.symm⟩

theorem free_iff_polynomial (m : Coherent X.R M) (x : X) :
    LocalRank.FreeNear M x (Forster.number M x) ↔ Proportional (absoluteLength M x) (ring x) := by
  constructor
  · intro t
    apply proportional_of_growth ((ring_profile X).law x)
    intro n
    exact LocalRank.length_eq X.T X.scalars M x X.atlas (RingHom.ext X.reduce_constant) t (n+1)
  exact fun t => (free_iff m x).mpr
    (growth_of_proportional ((absolute_profile m).law x) ((ring_profile X).law x) t)

theorem fibre_free_polynomial (f : X ⟶ Y) (m : Coherent X.R M) (x : X) :
    FibreFree f M x ↔ Proportional (relativeLength f M x) (fibreRing f x) := by
  rw [fibre_ring]
  exact free_iff_polynomial (coherent_pull _ m) (onFibre f (f.base x) x rfl)
end Oka.Grauert.AnalyticSpace.PrincipalParts
