module

public import Oka.FormalLiftsLinearTests
public import Oka.FormalLiftsFinite
public import Oka.LocalFibreRank

/-! The dimension of the actual obstruction stalk is bounded by d precisely when every finite test imposes at most d independent conditions on germs. -/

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

def pointKernel (n : ℕ) : Submodule ℂ (E u q c p N) :=
  (level u w q c p (coordinates D b p) n).range.comap (toLevel u N q c p a b n)

abbrev pointCount (n : ℕ) := Tests.count (pointKernel u w q c p a b n)

omit [LocallyCompactSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem point_decreasing : Antitone (pointKernel u w q c p a b) :=
  fun _ _ h _ e => down u w q c p (coordinates D b p) a (coordinates_closed D b p) _ h e

include a b hk hN hc
omit [SecondCountableTopology Y] in
theorem point_finite (n : ℕ) :
    FiniteDimensional ℂ (E u q c p N ⧸ pointKernel u w q c p a b n) := by
  have := LocalAdic.finite_level u N q c p _ a b hk hN (coordinates_closed D b p) hc n
  apply (Adic.finite_quotient (toLevel u N q c p a b n) _ ?_).1
  intro v hv
  rw [LinearMap.mem_ker] at hv
  exact ⟨0,(map_zero _).trans hv.symm⟩

abbrev projection := morph c p (cokernel.π (derivedMap u w q))

def localQuotient :
    (E u q c p N ⧸ (projection u w q c p).ker) ≃ₗ[ℂ] G c (obstruction u w q) p :=
  (projection u w q c p).quotKerEquivOfSurjective (ComplexStalk.onto c p _)

include hf hM
omit hc in
theorem projection_test (v : E u q c p N) :
    v ∈ (projection u w q c p).ker ↔ ∀ n, v ∈ pointKernel u w q c p a b n :=
  (ComplexStalk.exact c p (ShortComplex.exact_cokernel (derivedMap u w q)) v).trans
    (point_iff u w q c p a b hf hM hk hN v)

theorem point_bound (d : ℕ) :
    FiniteDimensional ℂ (G c (obstruction u w q) p) ∧ size u w q c p ≤ d ↔
      ∀ n, pointCount u w q c p a b n ≤ d := by
  rw [← Tests.bounded _ (point_decreasing u w q c p a b)
    (point_finite u w q c p a b hk hN hc) (projection_test u w q c p a b hf hM hk hN) d]
  let e := localQuotient u w q c p
  exact and_congr
    ⟨fun _ => Module.Finite.of_surjective _ e.symm.surjective,
     fun _ => Module.Finite.of_surjective _ e.surjective⟩ (by
       unfold size Tests.count
       rw [e.finrank_eq])

theorem point_single :
    FiniteDimensional ℂ (G c (obstruction u w q) p) ↔
      ∃ n, ∀ v : E u q c p N,
        Solves u w q c p (coordinates D b p) a (coordinates_closed D b p) v n →
          ∃ x, pushMap u q c p w x = v := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · obtain ⟨r,e⟩ := finite_test u w q c p a b hf hM hk hN h
    exact ⟨r,fun v => (e r le_rfl v).mpr⟩
  obtain ⟨n,t⟩ := h
  have := (Tests.sufficient _ (point_decreasing u w q c p a b)
    (point_finite u w q c p a b hk hN hc) (projection_test u w q c p a b hf hM hk hN)).mpr
    ⟨n,fun v hv => (ComplexStalk.exact c p
      (ShortComplex.exact_cokernel (derivedMap u w q)) v).mpr (t v hv)⟩
  exact Module.Finite.of_surjective _ (localQuotient u w q c p).surjective
end Oka.Grauert.FormalLifts
