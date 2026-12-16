module

public import Oka.SyzygyComputation
public import Oka.SyzygyPushforward
public import Oka.FibreSupportCohomology

/-! Natural identification of global sections of the derived image of a fibre-supported module. -/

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


def viaCycles (h : OverPoint f p M) :
    Sec (Cech.H σ I q) ⊤ ≃+ (under M).H q :=
  (common_kernel _ _ (over_onto σ h I q) (compute_onto I q)
    (fun x => (over_zero σ h I q x).trans (compute_zero I q x).symm)).choose

theorem via_apply (x : Sec (syz I q) ⊤) :
    viaCycles I σ q h (pointClass σ I q x) = compute I q x :=
  (common_kernel _ _ (over_onto σ h I q) (compute_onto I q)
    (fun x => (over_zero σ h I q x).trans (compute_zero I q x).symm)).choose_spec x

theorem via_natural (x : Sec (Cech.H σ I q) ⊤) :
    viaCycles J σ q k (action (ShortComplex.homologyMap (scMap a I J σ q)) ⊤ x) =
      Sheaf.H.map (mapAb a) q (viaCycles I σ q h x) := by
  obtain ⟨y,rfl⟩ := over_onto σ h I q x
  rw [point_natural,via_apply,via_apply,compute_natural]

theorem via_smul (s : Coeff S ⊤) (x : Sec (Cech.H σ I q) ⊤) :
    viaCycles I σ q h (s • x) =
      Sheaf.H.map (Serre.mult M (pull σ ⊤ s)) q (viaCycles I σ q h x) := by
  obtain ⟨y,rfl⟩ := over_onto σ h I q x
  rw [← pointClass_smul,via_apply,via_apply,compute_smul]

def compare : Sec (((direct σ).rightDerived q).obj M) ⊤ ≃+ (under M).H q := by
  let i := Cech.iso σ I q
  let L := ((direct σ).rightDerived q).obj M
  let v : Sec L ⊤ ≃+ Sec (Cech.H σ I q) ⊤ := {
    toFun := action i.hom ⊤
    invFun := action i.inv ⊤
    map_add' := map_add _
    left_inv := fun x => by
      change action i.inv ⊤ (action i.hom ⊤ x) = _
      rw [action_comp,i.hom_inv_id]
      rfl
    right_inv := fun x => by
      change action i.hom ⊤ (action i.inv ⊤ x) = _
      rw [action_comp,i.inv_hom_id]
      rfl }
  exact v.trans (viaCycles I σ q h)

theorem compare_natural (x : Sec (((direct σ).rightDerived q).obj M) ⊤) :
    compare J σ k q (action (((direct σ).rightDerived q).map a) ⊤ x) =
      Sheaf.H.map (mapAb a) q (compare I σ h q x) := by
  change viaCycles J σ q k (action (Cech.iso σ J q).hom ⊤
    (action (((direct σ).rightDerived q).map a) ⊤ x)) = _
  rw [action_comp,iso_natural,← action_comp,via_natural]
  rfl

end Oka.Grauert.Canonical
