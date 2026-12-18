module

public import Oka.CoverOpenStein

/-! Pass the support condition to the open cover and express the cohomology of the closed fibre on the open chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable (U : Opens Y) {Z Z' : Opens U}

theorem down_sup (L : Opens X) (Ω : I → Opens X) (s : Finset I) (y : L) :
    y.val ∈ s.sup Ω ↔ y ∈ s.sup (pieces L Ω) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert,Finset.sup_insert]
    exact or_congr Iff.rfl ih

theorem restrict_carries (h : Carries M (pre f O) (l.toFinset.sup Ω)) :
    Carries (localSource (f := f) M U) (pre (Locality.part f U) (down U O))
      (l.toFinset.sup (pieces (pre f U) Ω)) := by
  intro x hx hs
  exact (down_sup _ _ _ x).mp (h x.val hx (support_restrict M _ hs))

theorem dimension_open [T2Space X] [T1Space Y] (P : Equations S p (maximal D p))
    (a : Atlas A) (hp : P.closedAt D) (q : ℕ) :
    Module.finrank ℂ (cohomology u M q c p P 1) =
      Module.finrank ℂ (G (subScalars P.U c)
        (Parameter.image (openLift u P.U)
          (Adic.Q (openLift u P.U) (localSource (f := f) M P.U) P.list) q) P.x) := by
  rw [← (excision u M q c p P a hp 1).finrank_eq]
  unfold stalkPiece truncation
  rw [mixed_one]
end Oka.Grauert.Perfect
