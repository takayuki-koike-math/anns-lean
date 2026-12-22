module

public import Oka.HyperGrauert

/-! Cohomology of a termwise complex in a stable class, transported along localization to the derived category. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

variable {P : C → Prop} (s : Stable P)
include s

omit [HasDerivedCategory.{w} C] in
theorem Stable.short (T : ShortComplex C) (a : P T.X₁) (b : P T.X₂) (c : P T.X₃) :
    P T.homology :=
  s.of_iso T.homologyIsoCokernelLift (s.cokernel _ a (s.kernel T.g b c))

omit [HasDerivedCategory.{w} C] in
theorem Stable.homology {ι : Type*} {r : ComplexShape ι}
    (L : HomologicalComplex C r) (t : ∀ i, P (L.X i)) (n : ι) : P (L.homology n) :=
  s.short (L.sc n) (t _) (t _) (t _)

omit s in
def termIso (L : CochainComplex.Plus C) (n : ℤ) :
    coh (DerivedCategory.Plus.Q.obj L) n ≅ L.obj.homology n :=
  (DerivedCategory.homologyFunctorFactors C n).app L.obj

theorem Stable.terms (L : CochainComplex.Plus C) (t : ∀ i, P (L.obj.X i)) (n : ℤ) :
    P (coh (DerivedCategory.Plus.Q.obj L) n) :=
  s.of_iso (termIso L n) (s.homology L.obj t n)
end Oka.Grauert.Hyper
