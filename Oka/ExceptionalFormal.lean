module

public import Oka.ExceptionalDecomposition
public import Oka.ExceptionalCompletion
public import Oka.PointFormalFunctions

/-! Formal reconstruction of an isolated derived-image stalk and of global cohomology from the infinitesimal neighbourhoods of discrete exceptional fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) {E : Set Y} {p : Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (i : moduleSupport (Parameter.image u M q) ⊆ E) (d : Remmert.Isolated E)

abbrev localMap (M : SheafOfModules.{0} R) (p : Y) :=
  (LocalAdic.comparison u M q c p a b).comp (StalkModule.toHat c (Parameter.image u M q) p D)

def localEquiv (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
    (hd : FiniteDimensional ℂ (G c (Parameter.image u M q) p)) :
    G c (Parameter.image u M q) p ≃ₗ[ℂ] LocalAdic.pointSystem u M q c p b :=
  LinearEquiv.ofBijective (localMap u q c a b M p)
    ((LocalAdic.point_formal_functions u M q c p a b hf hM).comp
      (complete c (Parameter.image u M q) p D b (grauert_on_support u a b hf hM q).1 hd))

omit [LocallyCompactSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem local_apply (x : G c (Parameter.image u M q) p) (n : ℕ) :
    (localMap u q c a b M p x).val n = LocalAdic.toLevel u M q c p a b n x :=
  LocalAdic.onFibre_into u M q c p (LocalAdic.coordinates D b p) a (LocalAdic.coordinates_closed D b p) x n

def reconstruct (a : Atlas A) (b : Atlas B) (H : IsStein B)
    (hf : ProperSupport f M) (hM : Coherent R M) (hc : (D.map ⊤).comp c = b.scalars)
    (i : moduleSupport (Parameter.image u M q) ⊆ E) (d : Remmert.Isolated E) :
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    (under M).H q ≃ₗ[ℂ] ((p : E) → LocalAdic.pointSystem u M q c p.val b) :=
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  (decomposition u q c a b H hf hM i d).trans
    (LinearEquiv.piCongrRight (fun p =>
      localEquiv u q c a b hf hM (finite_germ u q c a b hf hM hc i d p.val)))

theorem reconstruct_apply (v : (under M).H q) (p : E) (n : ℕ) :
    (reconstruct u q c a b H hf hM hc i d v p).val n =
      LocalAdic.toLevel u M q c p.val a b n (sectionGerm u q c M p.val v) :=
  local_apply u q c a b _ n
end Oka.Grauert.Exceptional
