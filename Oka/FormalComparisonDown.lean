module

public import Oka.FormalComparisonLift

/-! The transition maps on ordinary fibre cohomology written with inequalities of orders, for composing changes of level without transports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic FormalLifts
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {I : Ideal (stalk S p)} (P : Equations S p I)

variable (M) {i j k : ℕ}

abbrev reduceTo (h : i ≤ j) :
    truncation u M p P j ⟶ truncation u M p P i :=
  Adic.arrow (openLift u P.U) (𝟙 (localSource (f := f) M P.U)) (mixed_le P.list h)

def lower (h : i ≤ j) :
    ↥(cohomology u M q c p P j) →ₗ[ℂ] ↥(cohomology u M q c p P i) :=
  Canonical.viaMap (reduceTo u M p P h) (openLift u P.U).σ q (subScalars P.U c)
    (fibreInc f P.U P.x)

theorem lower_apply (h : i ≤ j) (x : cohomology u M q c p P j) :
    lower u M q c p P h x =
      Sheaf.H.map ((TopCat.Sheaf.pullback AddCommGrpCat.{0} (fibreInc f P.U P.x)).map
        ((SheafOfModules.toSheaf _).map (reduceTo u M p P h))) q x := rfl

theorem lower_id (x : cohomology u M q c p P i) : lower u M q c p P le_rfl x = x := by
  rw [lower_apply,reduceTo,Adic.arrow_id,CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id,Sheaf.H.map_id_apply]

theorem lower_lower (h : i ≤ j) (l : j ≤ k) (x : cohomology u M q c p P k) :
    lower u M q c p P h (lower u M q c p P l x) = lower u M q c p P (h.trans l) x := by
  rw [lower_apply,lower_apply,lower_apply,← Sheaf.H.map_comp_apply,← Functor.map_comp,
    ← Functor.map_comp,reduceTo,reduceTo,Adic.arrow_comp,Category.id_comp]

theorem lower_family (v : compatible u M q c p P) (h : i ≤ j) :
    lower u M q c p P h (v.val j) = v.val i := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' h
  exact v.property l i

variable {M}
theorem lower_natural (h : i ≤ j) (x : cohomology u M q c p P j) :
    lower u N q c p P h (level u w q c p P j x) =
      level u w q c p P i (lower u M q c p P h x) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' h
  exact restrict_level u w q c p P l i x

variable (M) [T2Space X] [T1Space Y] (a : Atlas A) (hp : P.closedAt D)
theorem lower_specialize (h : i ≤ j) (x : E u q c p M) :
    lower u M q c p P h (specialize u M q c p P a hp j x) =
      specialize u M q c p P a hp i x := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' h
  exact transition_specialize u M q c p P a hp l i x
end Oka.Grauert.FormalComparison
