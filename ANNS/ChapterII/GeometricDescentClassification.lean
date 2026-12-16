module

public import ANNS.ChapterII.GeometricDescentRecover
public import ANNS.ChapterII.GeometricDescentSections

/-! # ANNS II.3.103. The classification bijection of I.7.35 is the one induced by the section sheaf. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

open CousinData (Datum DataClasses gaugeSetoid)
open CousinData.Vector (Model lemma_7_35)
open scoped CousinData.Vector

def datum (A : Cocycle (space B) r) : Datum S (ComplexGL r) := ⟨A.I,cocycle A⟩

def asData (A : Cocycle (space B) r) : DataClasses S (ComplexGL r) :=
  Quotient.mk (gaugeSetoid S _) (datum A)

def forgetRegularity (B : Functions S) (r : ℕ) :
    Cocycles (space B) r → DataClasses S (ComplexGL r) :=
  Quotient.lift (s := gaugeRelation (space B) r) asData
    (fun _ _ ⟨u⟩ ↦ Quotient.sound (gauge_related u))

theorem asData_recover {ι : Type} (c : CousinData.Cocycle ι S (ComplexGL r))
    (h : IsRegular c B) :
    asData (sheafData c h) = Quotient.mk (gaugeSetoid S _) (Datum.mk ι c) :=
  Quotient.sound (recover c h)

namespace Continuous

theorem injective : Function.Injective (forgetRegularity (Functions.continuous S) r) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro A L e
  have he : asData A = asData L := e
  exact (cocycle_eq _ _).mpr (gauge_iff.mpr (Quotient.exact he))

theorem surjective : Function.Surjective (forgetRegularity (Functions.continuous S) r) := by
  intro x
  refine Quotient.inductionOn x ?_
  rintro ⟨ι,c⟩
  exact ⟨ofCocycle (sheafData c (continuous_regular c)),asData_recover c _⟩

def dataEquiv (S : TopCat.{0}) (r : ℕ) :
    Cocycles (space (Functions.continuous S)) r ≃ DataClasses S (ComplexGL r) :=
  Equiv.ofBijective _ ⟨injective,surjective⟩

def bundleEquiv (S : TopCat.{0}) (r : ℕ) :
    Classes (space (Functions.continuous S)) r ≃ CousinData.Vector.Classes S r :=
  ((classification _ r).trans (dataEquiv S r)).trans (lemma_7_35 S r).symm

theorem bundleEquiv_apply {M : Modules.Mod (space (Functions.continuous S))} (b : Frames M r) :
    lemma_7_35 S r (bundleEquiv S r (ofModule b.rank)) = asData b.transition := by
  rw [bundleEquiv,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.trans_apply,classification_apply]
  rfl

end Continuous

end ANNS.ChapterII.Ringed.GeometricDescent
