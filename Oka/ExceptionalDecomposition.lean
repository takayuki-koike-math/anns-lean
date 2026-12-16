module

public import Oka.ExceptionalStalks
public import Oka.LerayOptimal

/-! Cohomology over a Stein base when the derived image is supported on a closed discrete set. The decomposition uses restriction of the Leray edge map to germs. -/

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

def sectionGerm (M : SheafOfModules.{0} R) (p : Y) :
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    (under M).H q →ₗ[ℂ] G c (Parameter.image u M q) p := by
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  let _ := sectionsModule c (Parameter.image u M q)
  exact (globalMap c p _).comp (Leray.linear u.σ c M q)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem natural (v : M ⟶ N) (x : (under M).H q) (p : Y) :
    morph c p (((direct u.σ).rightDerived q).map v) (sectionGerm u q c M p x) =
      sectionGerm u q c N p (Sheaf.H.map (Canonical.mapAb v) q x) := by
  change morph c p _ (germ c _ (show p ∈ (⊤ : Opens Y) from trivial)
    (Leray.edge u.σ M q x)) = _
  rw [morph_germ,Leray.natural]
  rfl

def decomposition (a : Atlas A) (b : Atlas B) (H : IsStein B)
    (hf : ProperSupport f M) (hM : Coherent R M)
    (i : moduleSupport (Parameter.image u M q) ⊆ E) (d : Remmert.Isolated E) :
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    (under M).H q ≃ₗ[ℂ] ((p : E) → G c (Parameter.image u M q) p.val) :=
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  let _ := sectionsModule c (Parameter.image u M q)
  (Leray.comparison u a b H hf hM c q).trans (sections c i d)

theorem component (v : (under M).H q) (p : E) :
    decomposition u q c a b H hf hM i d v p = sectionGerm u q c M p.val v := rfl

include a b hf hM hc i

include d in
theorem finite_germ (p : Y) : FiniteDimensional ℂ (G c (Parameter.image u M q) p) :=
  finite c D b hc (grauert_on_support u a b hf hM q) p ((d p).mono fun _ e k => e (i k))

include H in
theorem dimension (he : E.Finite) :
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    let _ := he.fintype
    Module.finrank ℂ ((under M).H q) =
      ∑ p : E, Module.finrank ℂ (G c (Parameter.image u M q) p.val) := by
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  let _ := sectionsModule c (Parameter.image u M q)
  exact (Leray.comparison u a b H hf hM c q).finrank_eq.trans
    (length_sum c D b hc (grauert_on_support u a b hf hM q) i he)
end Oka.Grauert.Exceptional
