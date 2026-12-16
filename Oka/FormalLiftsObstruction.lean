module

public import Oka.FormalLiftsGlobal
public import Oka.GenerationGlobal
public import Oka.ExceptionalStalks
public import Oka.CohomologyLinearMaps

/-! The cokernel of the map on global cohomology is the space of global sections of a coherent obstruction sheaf. The isomorphism respects the comparison map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre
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

abbrev derivedMap := ((direct u.σ).rightDerived q).map w
abbrev obstruction := cokernel (derivedMap u w q)
abbrev locus := moduleSupport (obstruction u w q)

def quotientSpace : ModuleCat.{0} ℂ :=
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  let _ := complexModule ((pull u.σ ⊤).comp c) N q
  ModuleCat.of ℂ ((under N).H q ⧸ (linearMap ((pull u.σ ⊤).comp c) q w).range)

def detect :
    let _ := complexModule ((pull u.σ ⊤).comp c) N q
    let _ := sectionsModule c (obstruction u w q)
    (under N).H q →ₗ[ℂ] Sec (obstruction u w q) ⊤ := by
  let _ := complexModule ((pull u.σ ⊤).comp c) N q
  let _ := sectionsModule c (obstruction u w q)
  let _ := sectionsModule c (Parameter.image u N q)
  let r : Sec (Parameter.image u N q) ⊤ →ₗ[ℂ] Sec (obstruction u w q) ⊤ :=
    { toFun := action (cokernel.π (derivedMap u w q)) ⊤
      map_add' := map_add _
      map_smul' := fun z y => map_smul _ (c z) y }
  exact r.comp (Leray.linear u.σ c N q)

include a b hf hM hk hN

theorem coherent : Coherent S (obstruction u w q) :=
  cokernel_coherent _ (grauert_on_support u a b hf hM q).1 (grauert_on_support u a b hk hN q)

include H

theorem detect_onto : Function.Surjective (detect u w q c) :=
  let pr := cokernel.π (derivedMap u w q)
  ((Generation.epi_iff pr D H (grauert_on_support u a b hk hN q)
    (coherent u w q a b hf hM hk hN)).mp inferInstance).comp
    (Leray.bijective q u a b H hk hN).surjective

theorem detect_zero (v : (under N).H q) :
    detect u w q c v = 0 ↔ ∃ x, Sheaf.H.map (Canonical.mapAb w) q x = v := by
  have d := Generation.coker (derivedMap u w q) D H (grauert_on_support u a b hf hM q)
    (grauert_on_support u a b hk hN q) (Leray.edge u.σ N q v)
  refine d.symm.trans ⟨?_,?_⟩
  · rintro ⟨s,hs⟩
    obtain ⟨x,rfl⟩ := (Leray.bijective q u a b H hf hM).surjective s
    exact ⟨x,(Leray.bijective q u a b H hk hN).injective
      ((Leray.natural u.σ q w x).symm.trans hs)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,Leray.natural u.σ q w x⟩

theorem ker :
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    let _ := complexModule ((pull u.σ ⊤).comp c) N q
    let _ := sectionsModule c (obstruction u w q)
    (linearMap ((pull u.σ ⊤).comp c) q w).range = (detect u w q c).ker := by
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  let _ := complexModule ((pull u.σ ⊤).comp c) N q
  let _ := sectionsModule c (obstruction u w q)
  exact Submodule.ext fun x => (detect_zero u w q c a b H hf hM hk hN x).symm

def quotientEquiv (a : Atlas A) (b : Atlas B) (H : IsStein B)
    (hf : ProperSupport f M) (hM : Coherent R M) (hk : ProperSupport f N) (hN : Coherent R N) :
    let _ := sectionsModule c (obstruction u w q)
    ↥(quotientSpace u w q c) ≃ₗ[ℂ] Sec (obstruction u w q) ⊤ := by
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  let _ := complexModule ((pull u.σ ⊤).comp c) N q
  let _ := sectionsModule c (obstruction u w q)
  exact (Submodule.quotEquivOfEq _ _ (ker u w q c a b H hf hM hk hN)).trans
    ((detect u w q c).quotKerEquivOfSurjective (detect_onto u w q c a b H hf hM hk hN))
end Oka.Grauert.FormalLifts
