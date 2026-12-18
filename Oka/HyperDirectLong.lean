module

public import Oka.HyperCompositeLong
public import Oka.HyperLerayBounds

/-! The Leray exact sequence in every positive degree for fibres of support dimension at most one. The outer map is arbitrary. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 135000
universe w w' w''
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable {Z : Type} [TopologicalSpace Z]
variable {L : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {k : TopCat.of Y ⟶ TopCat.of Z} {η : Arrow S L k}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c)
variable (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable [HasDerivedCategory.{w''} (SheafOfModules.{0} L)]
variable {M : SheafOfModules.{0} R}
open scoped ENat

def leray_long (η : Arrow S L k) (p : ProperSupport f M) (s : SeparatedOnSupport f M) (t : Coherent R M)
    (l : ∀ x, a.fibreModuleDim b m M x ≤ (1 : ℕ)) :
    LongSequence
      (fun i => ((direct η).rightDerived (i+1)).obj (push σ M))
      (fun i => ((direct (Ringed.compose σ η)).rightDerived (i+1)).obj M)
      (fun i => ((direct η).rightDerived i).obj (((direct σ).rightDerived 1).obj M))
      (crossMap (direct σ) (direct η) M (directZero σ)) :=
  compositeLong (direct σ) (direct η) M (directZero σ) (directComposition σ η)
    (fun _ q => a.vanish b m p s t l q)

def leray_long_proper [T2Space X] (η : Arrow S L k)
    (p : IsProperMap f) (t : Coherent R M)
    (l : ∀ x ∈ moduleSupport M, a.relativeDim b (σ := σ) x ≤ (1 : ℕ)) :
    LongSequence
      (fun i => ((direct η).rightDerived (i+1)).obj (push σ M))
      (fun i => ((direct (Ringed.compose σ η)).rightDerived (i+1)).obj M)
      (fun i => ((direct η).rightDerived i).obj (((direct σ).rightDerived 1).obj M))
      (crossMap (direct σ) (direct η) M (directZero σ)) :=
  a.leray_long b m η (properSupport_of_proper p M)
    (fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) t (a.fibre_bound_support b m t l)
end Oka.Grauert.Ringed.IsComplexSpace
