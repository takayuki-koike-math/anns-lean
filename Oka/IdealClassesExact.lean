module

public import Oka.IdealClassesCriterion

/-! Extension of classes and the kernel for arbitrary locally generated ideal systems on Stein bases. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {l m : List (Coeff S ⊤)} {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (H : IsStein B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}

variable (flat : ∀ y ∈ zeros P, FlatAlong u M y d)
variable (surj : ∀ y ∈ zeros P, Function.Surjective (FlatFamily.beta u M c a b q y))
include a b H hf hM hr flat surj

theorem exact_ext (K : Ideal (Coeff S ⊤)) (e : AnalyticSets.ext K = P)
    (hN : Coherent R N) (h : Presents d (pulled u P) v) :
    let _ := over u q M
    let _ := over u q N
    Function.Surjective (ClosedChange.mapH u q v) ∧
      LinearMap.ker (ClosedChange.mapH u q v) = kernelClasses u q M K := by
  subst P
  exact (sections_iff u q c d a b H hf hM hr hN h).mp
    (isIso u q c d a b hf hM hr ⟨K,rfl⟩ flat surj hN h)

theorem exact (l : Local P) (hN : Coherent R N) (h : Presents d (pulled u P) v) :
    let _ := over u q M
    let _ := over u q N
    Function.Surjective (ClosedChange.mapH u q v) ∧
      LinearMap.ker (ClosedChange.mapH u q v) = kernelClasses u q M (sections P) :=
  exact_ext u q c d a b H hf hM hr flat surj _ (l.extend D c H hr) hN h

theorem exact_proj (l : Local P) :
    let _ := over u q M
    let _ := over u q (quotient d (pulled u P) M)
    Function.Surjective (ClosedChange.mapH u q (proj d (pulled u P) M)) ∧
      LinearMap.ker (ClosedChange.mapH u q (proj d (pulled u P) M)) =
        kernelClasses u q M (sections P) :=
  IdealFamily.exact u q c d a b H hf hM hr flat surj l
    ((l.pulled u).coherent T d hM) ((l.pulled u).presents T d hM.1)
end Oka.Grauert.IdealFamily
