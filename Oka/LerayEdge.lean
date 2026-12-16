module

public import Oka.LerayQuotient

/-! The edge map H^q(X,M) → Γ(Y,R^q f_* M) for any map of ringed spaces, calculated using an arbitrary injective resolution. -/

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

abbrev imageSheaf (M : SheafOfModules.{0} R) (q : ℕ) :=
  ((direct σ).rightDerived q).obj M

abbrev representative : Sec (syz J q) ⊤ →+ Sec (imageSheaf σ M q) ⊤ :=
  (action (Cech.iso σ J q).inv ⊤).toAddMonoidHom.comp (pointClass σ J q)

theorem descend :
    ∃ e : (under M).H q →+ Sec (imageSheaf σ M q) ⊤, ∀ x,
      e (Canonical.compute J q x) = representative σ J q x := by
  let c := Canonical.compute J q
  let b := representative σ J q
  have h (x : Sec (syz J q) ⊤) (hx : c x = 0) : b x = 0 := by
    have e : pointClass σ J q x = 0 :=
      Cech.global_boundary σ ((topSec σ _).symm x) ((Canonical.compute_zero J q x).mp hx)
    exact (congrArg (action (Cech.iso σ J q).inv ⊤) e).trans (map_zero _)
  choose s hs using fun y => Canonical.compute_onto J q y
  have he (x : Sec (syz J q) ⊤) : b (s (c x)) = b x := by
    rw [← sub_eq_zero,← map_sub]
    exact h _ ((map_sub c _ _).trans (sub_eq_zero.mpr (hs _)))
  let e : (under M).H q →+ Sec (imageSheaf σ M q) ⊤ := {
    toFun y := b (s y)
    map_zero' := h _ (hs _)
    map_add' := by
      intro y z
      obtain ⟨u,rfl⟩ := Canonical.compute_onto J q y
      obtain ⟨v,rfl⟩ := Canonical.compute_onto J q z
      change b (s (c u + c v)) = b (s (c u)) + b (s (c v))
      rw [← map_add,he,he,he,map_add] }
  exact ⟨e,he⟩

def via : (under M).H q →+ Sec (imageSheaf σ M q) ⊤ :=
  (descend σ J q).choose

theorem via_compute (x : Sec (syz J q) ⊤) :
    via σ J q (Canonical.compute J q x) = representative σ J q x :=
  (descend σ J q).choose_spec x

theorem apply_class (x : Sec (syz J q) ⊤) :
    action (Cech.iso σ J q).hom ⊤ (representative σ J q x) = pointClass σ J q x := by
  change action _ ⊤ (action (Cech.iso σ J q).inv ⊤ _) = _
  rw [action_comp,Iso.inv_hom_id]
  rfl

theorem via_bijective (h : Good σ J) : Function.Bijective (via σ J q) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨t,rfl⟩ := Canonical.compute_onto J q x
    rw [via_compute,Canonical.compute_zero,← vanishes σ J q h]
    intro ht
    rw [← apply_class,ht,map_zero]
  · intro x
    obtain ⟨t,ht⟩ := onto σ J q h (action (Cech.iso σ J q).hom ⊤ x)
    refine ⟨Canonical.compute J q t,?_⟩
    rw [via_compute]
    apply Cech.inj (inferInstance : Mono (Cech.iso σ J q).hom) ⊤
    rw [apply_class,ht]
end Oka.Grauert.Leray
