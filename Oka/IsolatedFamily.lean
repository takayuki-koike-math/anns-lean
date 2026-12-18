module

public import Oka.IsolatedPresentation

/-! The unique ideal family with prescribed ideal at a point and unit ideal everywhere else. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Isolated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {D : Thickening S B}
variable {P : Ideals S} {p : Y} {U : Opens Y} {J : Ideal (stalk S p)}

def family (p : Y) (J : Ideal (stalk S p)) : Ideals S :=
  fun y => if h : p = y then h ▸ J else ⊤

theorem here (p : Y) (J : Ideal (stalk S p)) : family p J p = J := by
  simp [family]

theorem away {y : Y} (t : y ≠ p) (J : Ideal (stalk S p)) : family p J y = ⊤ :=
  dite_eq_right (Ne.symm t)

theorem subset (p : Y) (J : Ideal (stalk S p)) : zeros (family p J) ⊆ {p} := by
  intro y hy
  exact Classical.byContradiction fun h => hy (away h J)

theorem unique (h : P p = J) (k : zeros P ⊆ {p}) : P = family p J := by
  funext y
  by_cases r : y = p
  · subst y
    exact h.trans (here p J).symm
  · rw [away r]
    by_contra t
    exact r (k (show y ∈ zeros P from t))

theorem point [T1Space Y] (D : Thickening S B) (p : Y) :
    TraceFormal.pointIdeal D p = family p (maximal D p) :=
  unique (along_point p D) (zeros_along D isClosed_singleton).le

theorem powers (D : Thickening S B) (p : Y) (J : Ideal (stalk S p)) (n : ℕ) :
    let _ := StalkRing.ring D p
    power D (family p J) n = family p (J ^ n) := by
  let _ := StalkRing.ring D p
  apply unique
  · change (family p J p)^n = J^n
    rw [here]
  intro y hy
  by_contra t
  apply hy
  let _ := StalkRing.ring D y
  change (family p J y)^n = ⊤
  rw [away (show y ≠ p from t),Ideal.top_pow]
end Oka.Grauert.Isolated
