module

public import Oka.AdicFibreSystem
public import Oka.ParameterDimension

/-! The finite-dimensional terms of the cohomology system over an isolated zero. Only properness on the support is needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable {z w t : Coeff S ⊤}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (l : List (Coeff S ⊤))
variable (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hp : Only D l p) (hc : (D.map ⊤).comp c = b.scalars)


include a hf hp in
theorem compact_level (n : ℕ) : IsCompact (moduleSupport (Q u M (mixed l n))) :=
  (hf.compact (isCompact_singleton (x := p))).of_isClosed_subset (support_closed _)
    (fun x hx => ⟨support T M _ hx,overPoint u M p l a hp n x hx⟩)

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
include a hf hp hM hc

theorem finite_ambient (n : ℕ) :
    let _ := Serre.complexModule ((pull u.σ ⊤).comp c) (Q u M (mixed l n)) q
    FiniteDimensional ℂ ((under (Q u M (mixed l n))).H q) :=
  cartan_serre_support_thickening T a _ (pull_scalars u a b c hc)
    (compact_level u M p l a hf hp n) (coherent T M hM _) q

variable [T1Space Y]

theorem finite_level (n : ℕ) :
    FiniteDimensional ℂ (onLevel u M q c p l n) := by
  let _ := Serre.complexModule ((pull u.σ ⊤).comp c) (Q u M (mixed l n)) q
  let _ := OnFibre.scalarModule f p ((pull u.σ ⊤).comp c) (Q u M (mixed l n)) q
  have := finite_ambient u M q c p l a b hf hM hp hc n
  exact Module.Finite.of_surjective _
    (OnFibre.excision (overPoint u M p l a hp n) ((pull u.σ ⊤).comp c) q).surjective

theorem finite_direct (n : ℕ) :
    FiniteDimensional ℂ (E u q c p (Q u M (mixed l n))) := by
  have := finite_level u M q c p l a b hf hM hp hc n
  exact Module.Finite.of_surjective _ (fibreEquiv u M q c p l a hp n).symm.surjective
end Oka.Grauert.Adic
