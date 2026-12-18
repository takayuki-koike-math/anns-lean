module

public import Oka.HyperTotalInvariant
public import Oka.HyperTermsEuler

/-! Finite bidegree support gives a bounded total cochain complex with an explicit set of possible total degrees. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 139000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {P : D → Prop} {w : D → ℤ} {A B : D}
open HomologicalComplex₂
variable (K : HomologicalComplex₂ D (.up ℤ) (.up ℤ))
variable [K.HasTotal (.up ℤ)]
variable {F : Finset (ℤ × ℤ)} (z : ∀ x ∉ F, IsZero ((K.X x.1).X x.2))

def finitePlus (L : CochainComplex D ℤ) {I : Finset ℤ} (e : ∀ i ∉ I, IsZero (L.X i)) :
    CochainComplex.Plus D := by
  refine ⟨L,?_⟩
  obtain ⟨l,t⟩ := I.bddBelow
  exact ⟨l,(CochainComplex.isStrictlyGE_iff L l).mpr
    (fun i h => e i (fun v => h.not_ge (t v)))⟩

abbrev totalPlus : CochainComplex.Plus D :=
  finitePlus (K.total (.up ℤ)) (total_zero K z)

theorem totalPlus_X (n : ℤ) :
    (totalPlus K z).obj.X n = (K.total (.up ℤ)).X n := rfl

theorem totalPlus_finite (n : ℤ) (h : n ∉ F.image (fun x : ℤ × ℤ => x.1 + x.2)) :
    IsZero ((totalPlus K z).obj.X n) :=
  total_zero K z n h
end Oka.Grauert.Hyper.Numeric
