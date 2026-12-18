module

public import Oka.FormalLiftsDimension
public import Oka.ExceptionalFibre

/-! A finite dimensional obstruction stalk gives a finite lifting test for every class at once. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic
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
variable (hc : (D.map ⊤).comp c = b.scalars)

abbrev size := Module.finrank ℂ (G c (obstruction u w q) p)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem off (h : p ∉ locus u w q) :
    Function.Surjective (pushMap u q c p w) := by
  intro v
  exact (ComplexStalk.exact c p (ShortComplex.exact_cokernel (derivedMap u w q)) v).mp
    (germ_zero c h _)

include a b hf hM hk hN

theorem off_iff : p ∉ locus u w q ↔ Function.Surjective (pushMap u q c p w) := by
  refine ⟨off u w q c p,?_⟩
  intro h
  apply Relative.off_of_germs (coherent u w q a b hf hM hk hN).1
  intro U hp s
  obtain ⟨v,hv⟩ := ComplexStalk.onto c p (cokernel.π (derivedMap u w q))
    (ComplexStalk.germ c _ hp s)
  obtain ⟨x,rfl⟩ := h v
  obtain ⟨V,j,k,e⟩ := ComplexStalk.vanishes (c := c) (M := obstruction u w q)
    (hv.symm.trans (zero_morph c (cokernel.condition (derivedMap u w q)) x))
  exact ⟨V,j,k,e⟩

variable (hd : FiniteDimensional ℂ (G c (obstruction u w q) p))
include hd

theorem sufficient {n : ℕ} (hn : size u w q c p ≤ n)
    (v : E u q c p N) {x : E u q c p M}
    (h : InPower c p (maximal D p) (Parameter.image u N q) n (v - pushMap u q c p w x)) :
    ∃ y, pushMap u q c p w y = v := by
  let L := obstruction u w q
  let _ := StalkRing.ring D p
  let _ := structureAt c L p
  apply (ComplexStalk.exact c p (ShortComplex.exact_cokernel (derivedMap u w q)) v).mp
  have k := preserve c p (maximal D p) (cokernel.π (derivedMap u w q)) h
  change InPower c p _ L n (morph _ _ _ (v - morph c p (derivedMap u w q) x)) at k
  rw [map_sub,zero_morph c (cokernel.condition (derivedMap u w q)),sub_zero] at k
  change morph c p (cokernel.π (derivedMap u w q)) v ∈
    (⊥ : Submodule (stalk S p) (G c L p))
  rw [← Exceptional.annihilation c L p D b (coherent u w q a b hf hM hk hN).1 hd]
  exact Exceptional.decreasing _ _ hn k

theorem finite_test :
    ∃ r : ℕ, ∀ n ≥ r, ∀ v : E u q c p N,
      (∃ x, pushMap u q c p w x = v) ↔
      Solves u w q c p (coordinates D b p) a (coordinates_closed D b p) v n := by
  obtain ⟨r,h⟩ := approximation u w c p (coordinates D b p) a b hf hM hk hN
    (coordinates_closed D b p) (size u w q c p)
  refine ⟨r,fun n hn v =>
    ⟨fun ⟨x,e⟩ => solves_of_eq u w q c p _ a _ e n,fun e => ?_⟩⟩
  obtain ⟨x,hx⟩ := h n hn q v e
  exact sufficient u w q c p a b hf hM hk hN hd le_rfl v hx
end Oka.Grauert.FormalLifts
