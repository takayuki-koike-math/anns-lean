module

public import Oka.NaturalFibreSections
public import Oka.ComplexStalkExact

/-! A natural comparison on genuine complex stalks for sheaves supported over a single point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Canonical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Serre Resolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (a : M ⟶ N) (I : InjectiveResolution M) (J : InjectiveResolution N)
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {p : Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable [T1Space Y] (h : OverPoint f p M) (k : OverPoint f p N)
variable (q : ℕ)
variable (c : ℂ →+* Coeff S ⊤)
open ComplexStalk


variable {L L' : SheafOfModules.{0} S}

omit [T1Space Y] in
theorem sections_natural (e : L ⟶ L') (hL : PointSupported p L) (hL' : PointSupported p L')
    (x : G c L p) :
    let _ := sectionsModule c L
    let _ := sectionsModule c L'
    (sectionsEquiv c hL').symm (morph c p e x) =
      action e ⊤ ((sectionsEquiv c hL).symm x) := by
  let _ := sectionsModule c L
  let _ := sectionsModule c L'
  obtain ⟨y,rfl⟩ := (sectionsEquiv c hL).surjective x
  rw [LinearEquiv.symm_apply_apply]
  apply (sectionsEquiv c hL').injective
  rw [LinearEquiv.apply_symm_apply]
  exact morph_germ c e _ y

def ambient :
    let _ := complexModule ((pull σ ⊤).comp c) M q
    G c (((direct σ).rightDerived q).obj M) p ≃ₗ[ℂ] (under M).H q := by
  let I := injectiveResolution M
  let _ := sectionsModule c (((direct σ).rightDerived q).obj M)
  let _ := complexModule ((pull σ ⊤).comp c) M q
  exact (sectionsEquiv c (over_direct σ h q)).symm.trans
    { compare I σ h q with
      map_smul' := by
        intro r x
        change viaCycles I σ q h (action (Cech.iso σ I q).hom ⊤ (c r • x)) = _
        rw [map_smul]
        exact via_smul I σ h q (c r) _ }

theorem ambient_natural (x : G c (((direct σ).rightDerived q).obj M) p) :
    let _ := complexModule ((pull σ ⊤).comp c) M q
    let _ := complexModule ((pull σ ⊤).comp c) N q
    ambient σ k q c (morph c p (((direct σ).rightDerived q).map a) x) =
      Sheaf.H.map (mapAb a) q (ambient σ h q c x) := by
  let _ := sectionsModule c (((direct σ).rightDerived q).obj M)
  let _ := sectionsModule c (((direct σ).rightDerived q).obj N)
  let _ := complexModule ((pull σ ⊤).comp c) M q
  let _ := complexModule ((pull σ ⊤).comp c) N q
  change compare (injectiveResolution N) σ k q
    ((sectionsEquiv c (over_direct σ k q)).symm
      (morph c p (((direct σ).rightDerived q).map a) x)) = _
  rw [sections_natural c _ (over_direct σ h q) (over_direct σ k q),compare_natural a
    (injectiveResolution M) (injectiveResolution N) σ h k]
  rfl

end Oka.Grauert.Canonical
