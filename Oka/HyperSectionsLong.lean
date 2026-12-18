module

public import Oka.HyperCompositeLong
public import Oka.HyperSectionsFive
public import Oka.HyperFibreSupport

/-! The full Leray exact sequence of sections on an open subset for fibres of support dimension at most one. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 133000
universe w w' w'' w'''
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (V : Opens Y)
variable [HasDerivedCategory.{w''} (ModuleCat.{0} (Coeff S V))]
attribute [local instance] DerivedSections.additive
variable [HasDerivedCategory.{w'''} (ModuleCat.{0} (Coeff R (pre f V)))]
variable {M : SheafOfModules.{0} R}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
open scoped ENat

open DerivedSections

def sections_long (p : ProperSupport f M) (s : SeparatedOnSupport f M) (t : Coherent R M)
    (l : ∀ x, a.fibreModuleDim b m M x ≤ (1 : ℕ)) :
    LongSequence
      (fun i => (derived S V (i+1)).obj (push σ M))
      (fun i => overInverse σ V M (i+1))
      (fun i => (derived S V i).obj (((direct σ).rightDerived 1).obj M))
      (crossMap (direct σ) (ev S V) M (directZero σ)) :=
  (Pages.twoRows (only_rows (direct σ) (ev S V) M
      (fun _ q => a.vanish b m p s t l q))
    (B := fun i => overInverse σ V M (i+1))
    (fun i => lerayLimit σ V M (i+1))).transport
      (fun i => horizontal (direct σ) (ev S V) M (directZero σ) (i+1))
      (fun _ => Iso.refl _)
      (fun i => grothendieckTerm (direct σ) (ev S V) M i 1)
end Oka.Grauert.Ringed.IsComplexSpace
