module

public import Oka.FiniteCoverImage

/-! A single bounded complex works in every degree. The parameter lists may depend on the point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)

def Calculates (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (h : ℕ → Y → ℕ) (p : Y) : Prop :=
  ∃ (C : Tower S) (O : Opens Y) (m : ℕ), p ∈ O ∧ HasModels C O ∧ Bounded C m ∧
    ∀ q, Computes D c C O q (h q)

theorem Calculates.matrices {c : ℂ →+* Coeff S ⊤} {h : ℕ → Y → ℕ}
    (r : Calculates D c h p) (hr : Coherent S (SheafOfModules.unit S)) (q : ℕ) :
    MatricesAt B (h q) p := by
  obtain ⟨C,O,m,hp,hc,hb,w⟩ := r
  exact (w q).at_point hr hc hb hp

theorem Calculates.consequences {c : ℂ →+* Coeff S ⊤} {h : ℕ → Y → ℕ}
    (r : ∀ p, Calculates D c h p) (hr : Coherent S (SheafOfModules.unit S)) (q : ℕ) :
    UpperSemicontinuous (h q) ∧ ∀ j, AnalyticSubset B {p | j ≤ h q p} :=
  ⟨upper fun p => (r p).matrices hr q, jump fun p => (r p).matrices hr q⟩

def cutSize (M : SheafOfModules.{0} R) (s : Y → List (Coeff S ⊤)) (q : ℕ) (p : Y) :=
  Module.finrank ℂ (G c (Parameter.image u (Adic.Q u M (s p)) q) p)

theorem calculate_cuts [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
    (hf : ProperSupport f M) (hM : Coherent R M)
    (hc : (D.map ⊤).comp c = b.scalars)
    (s : Y → List (Coeff S ⊤)) (reg : ∀ p, BaseRegular D p (s p))
    (span : ∀ p, Spans D p (s p)) (h : ∀ p, Along u M p d (s p)) (p : Y) :
    Calculates D c (cutSize u c M s) p := by
  obtain ⟨C,hC⟩ := hf.cover a p
  have r : GoodCover R B f C.small C.s.toList := cover_leray C T g
  have t := cover_chart C hC
  refine ⟨_,C.base,_,C.mem,r.models u a b hf hM t,bounded u,?_⟩
  intro q y hy
  exact r.rank u c d b hf hM t hy (h y) (reg y) (span y)
    (RingHom.ext (LocalRank.evaluate D c y b hc)) q
end Oka.Grauert.Perfect
