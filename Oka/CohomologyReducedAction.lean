module

public import Oka.NaturalFibreStalk
public import Oka.ThickScalars
public import Oka.GlobalConstants
public import Oka.ClosedSupportUnit

/-! Restriction of scalars along the reduction preserves the actual cohomology groups and their compatible complex scalar structures. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Serre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
open Cartan Stein Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable (T : Thickening R A) (K : SheafOfModules.{0} A.R) (c : ℂ →+* Coeff R ⊤)


theorem forget_mult (a : Coeff R ⊤) :
    mult ((Layers.forget T).obj K) a = mult K (T.map ⊤ a) := by
  ext U x
  change T.map U.unop (ρ R le_top a) • (show Sec K U.unop from x) =
    ρ A.R (le_top (a := U.unop)) (T.map ⊤ a) • (show Sec K U.unop from x)
  rw [T.map_res]

def changeRing {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
    (d : ℂ →+* Coeff S ⊤) (M : SheafOfModules.{0} R) (N : SheafOfModules.{0} S)
    (i : under M ≅ under N)
    (e : ∀ z : ℂ, mult M (c z) ≫ i.hom = i.hom ≫ mult N (d z)) (q : ℕ) :
    let _ := complexModule c M q
    let _ := complexModule d N q
    (under M).H q ≃ₗ[ℂ] (under N).H q := by
  let _ := complexModule c M q
  let _ := complexModule d N q
  refine { ClosedSupport.isoH i q with map_smul' := ?_ }
  intro z x
  change Sheaf.H.map i.hom q (Sheaf.H.map (mult M (c z)) q x) =
    Sheaf.H.map (mult N (d z)) q (Sheaf.H.map i.hom q x)
  rw [← Sheaf.H.map_comp_apply,← Sheaf.H.map_comp_apply,e]

def forgetEquiv (a : Atlas A) (hc : (T.map ⊤).comp c = a.scalars) (q : ℕ) :
    let _ := complexModule c ((Layers.forget T).obj K) q
    let _ := complexModule a.scalars K q
    (under ((Layers.forget T).obj K)).H q ≃ₗ[ℂ] (under K).H q :=
  changeRing c a.scalars ((Layers.forget T).obj K) K (Iso.refl _) (by
    intro z
    rw [Iso.refl_hom,Category.comp_id,Category.id_comp,forget_mult,← hc]
    rfl) q

theorem forget_dim (a : Atlas A) (hc : (T.map ⊤).comp c = a.scalars) (q : ℕ) :
    let _ := complexModule c ((Layers.forget T).obj K) q
    let _ := complexModule a.scalars K q
    Module.finrank ℂ ((under ((Layers.forget T).obj K)).H q) =
      Module.finrank ℂ ((under K).H q) :=
  let _ := complexModule c ((Layers.forget T).obj K) q
  let _ := complexModule a.scalars K q
  (forgetEquiv T K c a hc q).finrank_eq

end Oka.Grauert.Serre
