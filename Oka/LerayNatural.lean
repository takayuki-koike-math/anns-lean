module

public import Oka.LerayEdge

/-! Independence of the resolution, functoriality in the coefficient module and compatibility with the global ring on the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Resolution
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable {M N : SheafOfModules.{0} R} (J : InjectiveResolution M) (q : ℕ)

theorem via_natural (a : M ⟶ N) (K : InjectiveResolution N) (x : (under M).H q) :
    action (((direct σ).rightDerived q).map a) ⊤ (via σ J q x) =
      via σ K q (Sheaf.H.map (Canonical.mapAb a) q x) := by
  obtain ⟨y,rfl⟩ := Canonical.compute_onto J q x
  rw [← Canonical.compute_natural a J K,via_compute,via_compute]
  apply Cech.inj (inferInstance : Mono (Cech.iso σ K q).hom) ⊤
  rw [action_comp,Canonical.iso_natural,← action_comp,apply_class,
    Canonical.point_natural,apply_class]

def edge (M : SheafOfModules.{0} R) (q : ℕ) :
    (under M).H q →+ Sec (imageSheaf σ M q) ⊤ := via σ (injectiveResolution M) q

theorem independent : via σ J q = edge σ M q := by
  ext x
  have e := via_natural σ J q (𝟙 M) (injectiveResolution M) x
  rw [CategoryTheory.Functor.map_id] at e
  change via σ J q x = via σ (injectiveResolution M) q
    (Sheaf.H.map ((SheafOfModules.toSheaf R).map (𝟙 M)) q x) at e
  rw [CategoryTheory.Functor.map_id,Sheaf.H.map_id_apply] at e
  exact e

theorem natural (a : M ⟶ N) (x : (under M).H q) :
    action (((direct σ).rightDerived q).map a) ⊤ (edge σ M q x) =
      edge σ N q (Sheaf.H.map (Canonical.mapAb a) q x) :=
  via_natural σ (injectiveResolution M) q a (injectiveResolution N) x

theorem edge_compute (x : Sec (syz J q) ⊤) :
    edge σ M q (Canonical.compute J q x) = representative σ J q x := by
  rw [← independent σ J,via_compute]

theorem edge_zero (x : Sec M ⊤) :
    edge σ M 0 (hzero M x) = action (zeroth σ M).inv ⊤ ((topSec σ M).symm x) := by
  change edge σ M 0 (Canonical.compute (injectiveResolution M) 0 x) = _
  rw [edge_compute]
  exact action_comp (Cech.π σ (injectiveResolution M) 0)
    (Cech.iso σ (injectiveResolution M) 0).inv ((topSec σ M).symm x)

theorem edge_smul (s : Coeff S ⊤) (x : (under M).H q) :
    edge σ M q (Sheaf.H.map (Serre.mult M (pull σ ⊤ s)) q x) =
      s • edge σ M q x := by
  let I := injectiveResolution M
  obtain ⟨y,rfl⟩ := Canonical.compute_onto I q x
  rw [← Canonical.compute_smul,edge_compute,edge_compute]
  change action (Cech.iso σ I q).inv ⊤ (pointClass σ I q (pull σ ⊤ s • y)) =
    s • action (Cech.iso σ I q).inv ⊤ (pointClass σ I q y)
  rw [pointClass_smul,map_smul]

theorem edge_bijective (h : Good σ J) : Function.Bijective (edge σ M q) := by
  rw [← independent σ J]
  exact via_bijective σ J q h
end Oka.Grauert.Leray
