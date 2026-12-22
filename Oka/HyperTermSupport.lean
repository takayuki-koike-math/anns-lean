module

public import Oka.HyperFromTerms
public import Oka.ParameterCoherence
public import Oka.GodementSequence

/-! Support bounds for termwise complexes without a separation assumption on the target. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe w w'
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (L : CochainComplex.Plus (SheafOfModules.{0} R))

omit [HasDerivedCategory.{w} (SheafOfModules.{0} R)] [HasDerivedCategory.{w'} (SheafOfModules.{0} S)] in
theorem short_support (T : ShortComplex (SheafOfModules.{0} R)) :
    moduleSupport T.homology ⊆ moduleSupport T.X₂ := by
  refine (Parameter.epi_support T.cycles T.homologyπ).trans ?_
  apply support_le
  intro V i s
  have e : Mono T.iCycles := inferInstance
  apply Cech.inj e V
  rw [map_zero]
  exact zero_off T.X₂ i _

omit [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]

theorem term_support (i : ℤ) :
    moduleSupport (coh (DerivedCategory.Plus.Q.obj L) i) ⊆ moduleSupport (L.obj.X i) := by
  rw [Locality.support_iso (termIso L i)]
  exact short_support (L.obj.sc i)

theorem term_proper (p : ∀ i, ProperSupport f (L.obj.X i)) (i : ℤ) :
    ProperSupport f (coh (DerivedCategory.Plus.Q.obj L) i) :=
  Godement.proper_subset (p i) (term_support L i)

theorem term_separated (s : ∀ i, SeparatedOnSupport f (L.obj.X i)) (i : ℤ) :
    SeparatedOnSupport f (coh (DerivedCategory.Plus.Q.obj L) i) :=
  fun y _ e _ d => s i y ⟨term_support L i e.1,e.2⟩ ⟨term_support L i d.1,d.2⟩
end Oka.Grauert.Hyper
