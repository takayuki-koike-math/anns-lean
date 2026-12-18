module

public import Oka.IdealFamilySpan

/-! A locally generated prescription of submodules of the stalks is precisely realized by the associated subsheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}

def FinitelyGenerated (P : ∀ y, Part c M y) : Prop :=
  ∀ p : Y, ∃ U : Opens Y, p ∈ U ∧ ∃ (I : Type) (_ : Fintype I) (s : I → Sec M U),
    ∀ y (hy : y ∈ U), P y = familyAt c s hy

variable {P : ∀ y, Part c M y}

def vectors (s : I → Sec M U) (h : ∀ y (hy : y ∈ U), P y = familyAt c s hy) (i : I) :
    Sec (constrained c P) U :=
  sectionOf c P (s i) (fun _ hy => by rw [h _ hy]; exact family_mem c s hy i)

theorem FinitelyGenerated.image (k : FinitelyGenerated c P) (p : Y) :
    stalkImage c (condition c P) p = P p := by
  let _ := structureAt c M p
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    exact into_condition c P z
  obtain ⟨U,hp,I,fI,s,h⟩ := k p
  rw [h p hp]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact into c (condition c P) (s i) (show (condition c P).obj (op U) from vectors c s h i).property hp

theorem FinitelyGenerated.kernel (k : FinitelyGenerated c P) (p : Y)
    (x : ComplexStalk.G c M p) :
    ComplexStalk.morph c p (reduce c P) x = 0 ↔ x ∈ P p := by
  rw [← k.image c p]
  exact ComplexStalk.exact c p (ShortComplex.exact_cokernel (inclusion c P)) x
end Oka.Grauert.IdealFamily
