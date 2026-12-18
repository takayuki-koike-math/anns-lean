module

public import Oka.RegularFibre
public import Oka.LocalTopChange

/-! Identification at every order between the jet comparison in global stalk coordinates and the comparison on the open chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {I : Ideal (stalk S p)} (P : Equations S p I)

def jetChart (n : ℕ) : jet u M q c p I n ≃ₗ[ℂ]
    residue (openThick D P.U) (subScalars P.U c) P.x
      (Locality.localImage u M q P.U) (mixed P.list n) :=
  Submodule.Quotient.equiv _ _ (germOpen u M q c p P) (by
    ext x
    obtain ⟨v,rfl⟩ := (germOpen u M q c p P).surjective x
    constructor
    · rintro ⟨w,hw,he⟩
      have e := (germOpen u M q c p P).injective
        (show germOpen u M q c p P w = germOpen u M q c p P v from he)
      exact (mem_filtration u M q c p P v n).mp (e ▸ hw)
    · intro h
      exact ⟨v,(mem_filtration u M q c p P v n).mpr h,rfl⟩)

theorem jetChart_mk (n : ℕ) (v : E u q c p M) :
    jetChart u M q c p P n (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (germOpen u M q c p P v) := rfl

abbrev chartComparison (n : ℕ) :=
  Adic.compare (openLift u P.U) (localSource (f := f) M P.U) q (subScalars P.U c)
    P.x (mixed P.list n)

variable [T2Space X] [T1Space Y] (a : Atlas A) (hp : P.closedAt D)

theorem change_chart (n : ℕ) (v : jet u M q c p I n) :
    LocalAdic.change u M q c p P a hp n v =
      excision u M q c p P a hp n
        (chartComparison u M q c p P n (jetChart u M q c p P n v)) := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rfl
end Oka.Grauert.LocalBase
