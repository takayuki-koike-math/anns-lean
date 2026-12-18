module

public import Oka.SubspaceDirect
public import Oka.ConvexReduction

/-! Cartan extension for coherent modules on possibly nonreduced Stein spaces, to any closed analytic subset endowed with its reduced structure. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

variable (H : IsStein B) (h : AnalyticSubset B E) (k : Coherent S M)
include H h k

theorem extend (x : Sec (sheaf D c M E) ⊤) :
    ∃ y : Sec M ⊤, restrict D c E y = x := by
  have b := Convexity.atlas_of_stein H
  have l := push_coherent D b h (coherent D c b (local_of_closed h) k)
  exact (Generation.epi_iff (unit D c M E) D H k l).mp (epi_unit D c h.closed M) x

theorem extend_classes (q : ℕ) :
    Function.Surjective (classes D c M h.closed q) :=
  classes_surjective D c M h.closed q
    (D.theoremB H (kernel_coherent D c (Convexity.atlas_of_stein H) h k) (Nat.succ_pos _))

omit H h k [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem restrict_exact (z : Sec M ⊤) :
    restrict D c E z = 0 ↔ ∀ p : E,
      let _ := structureAt c M p.val
      ComplexStalk.germ c M (p := p.val) trivial z ∈
        along D E p.val • (⊤ : Submodule (stalk S p.val) (ComplexStalk.G c M p.val)) := by
  constructor
  · intro e p
    let _ := structureAt c M p.val
    have l := congrArg (value D c (M := M) (⟨p,trivial⟩ : cut E (⊤ : Opens Y))) e
    rw [value_restrict,map_zero] at l
    exact (Submodule.Quotient.mk_eq_zero _).mp l
  · intro e
    apply ext D c
    intro x
    let _ := structureAt c M x.val.val
    rw [value_restrict,map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (e x.val)
end Oka.Grauert.Restriction
