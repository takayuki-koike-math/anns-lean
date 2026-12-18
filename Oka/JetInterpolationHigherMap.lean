module

public import Oka.JetInterpolationLinear
public import Oka.FormalComparisonDefectRank

/-! Arbitrary pointwise linear images of finite jets of higher direct image germs can be independently prescribed by a single global cohomology class over an isolated set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre FormalLifts FormalComparison
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)
variable {F : Set Y} (d : Remmert.Isolated F)
variable (J : ∀ y : F, Ideal (stalk S y.val)) (hJ : ∀ y, Locality.AtPoint D y.val (J y))
variable (P : ∀ y, Equations S y.val (J y)) (hp : ∀ y, (P y).closedAt D)
variable (n : F → ℕ)
variable {V : F → Type} [∀ y, AddCommGroup (V y)] [∀ y, Module ℂ (V y)]
variable (φ : ∀ y : F, E u q c y.val M →ₗ[ℂ] V y)
variable (hφ : ∀ y : F, ∃ k, ∀ x, x ∈ power D c (Parameter.image u M q) y.val k → φ y x = 0)

def restriction :
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    (under M).H q →ₗ[ℂ] ∀ y : F, (φ y).range :=
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  let _ := sectionsModule c (Parameter.image u M q)
  (evaluation c φ).comp (Leray.linear u.σ c M q)

include a b H hf hM d hφ

theorem restriction_onto :
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    Function.Surjective (restriction u q c φ) :=
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  let _ := sectionsModule c (Parameter.image u M q)
  (JetInterpolation.onto D c d b (grauert_on_support u a b hf hM q) H φ hφ).comp
    (Leray.bijective q u a b H hf hM).surjective

theorem values (v : ∀ y : F, E u q c y.val M) :
    ∃ t : (under M).H q, ∀ y, φ y (Exceptional.sectionGerm u q c M y.val t) = φ y (v y) := by
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  obtain ⟨t,ht⟩ := restriction_onto u q c a b H hf hM d φ hφ (fun y => ⟨φ y (v y),v y,rfl⟩)
  exact ⟨t,fun y => congrArg Subtype.val (congrFun ht y)⟩
end Oka.Grauert.JetInterpolation
