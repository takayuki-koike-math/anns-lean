module

public import Oka.FormalLiftsUniform
public import Oka.GenerationDerived

/-! For an epimorphism, every obstruction is supported where the next direct image of the kernel is supported. In particular the test ignores fibres meeting its support only in a finite set. -/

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

include a b hf hM hk hN hc H
theorem finite_codim_test (h : FiniteDimensional ℂ (quotientSpace u w q c)) :
    ∃ r : ℕ, ∀ n ≥ r, ∀ v : (under N).H q,
      (∃ x, Sheaf.H.map (Canonical.mapAb w) q x = v) ↔
        ∀ y : locus u w q, LiftsAt u w q c y.val a b v n := by
  obtain ⟨r,e⟩ := uniform u w c a b H hf hM hk hN hc (Q := fun j => j = q)
    (fun j hj => by rw [hj]) ((finite_iff u w q c a b H hf hM hk hN hc).mp h)
  exact ⟨r,fun n hn => e n hn q rfl⟩

omit hk H hc
include c
variable [Epi w]

theorem kernel_support :
    locus u w q ⊆ moduleSupport (Parameter.image u (kernel w) (q+1)) := by
  intro y hy
  by_contra hz
  apply (off_iff u w q c y a b hf hM (hf.mono (Parameter.epi_support M w)) hN).mpr _ hy
  let L := Horseshoe.longExact (direct u.σ) (Generation.kernel_exact (v := w))
  intro x
  exact (ComplexStalk.exact c y (L.last q).exact x).mp ((Principal.off_stalk c y hz).elim _ _)

theorem kernel_bad : locus u w q ⊆ Exceptional.bad f (kernel w) :=
  (kernel_support u w q c a b hf hM hN).trans
    (Exceptional.support u (q+1) a b (hf.mono (Principal.support_kernel w))
      (kernel_coherent w hM hN) (Nat.succ_pos q))

include H hc

theorem epimorphism (he : (Exceptional.bad f (kernel w)).Finite) :
    ∃ r : ℕ, ∀ n ≥ r, ∀ j, ∀ v : (under N).H j,
      (∃ x, Sheaf.H.map (Canonical.mapAb w) j x = v) ↔
        ∀ y : Exceptional.bad f (kernel w), LiftsAt u w j c y.val a b v n := by
  obtain ⟨r,e⟩ := uniform u w c a b H hf hM (hf.mono (Parameter.epi_support M w)) hN hc
    (Q := fun _ => True) (fun j _ => kernel_bad u w j c a b hf hM hN) he
  exact ⟨r,fun n hn j => e n hn j trivial⟩

omit hc in
include u in
theorem surjective (he : ∀ y, (moduleSupport (kernel w) ∩ Fiber f y).Finite) :
    Function.Surjective (Sheaf.H.map (Canonical.mapAb w) q) := by
  intro v
  apply (global_germs u w q c a b H hf hM (hf.mono (Parameter.epi_support M w)) hN v).mpr
  intro y
  exact off u w q c y (fun t => kernel_bad u w q c a b hf hM hN t (he y)) _
end Oka.Grauert.FormalLifts
