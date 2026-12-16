module

public import Oka.PointQuotient
public import Oka.CohomologyCompute

/-! Direct image over a point compared linearly with ordinary sheaf cohomology, via the same quotient of global sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Serre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable [Subsingleton Y] [Nonempty Y]
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
open Resolution



theorem additive_comparison (J : InjectiveResolution M) (q : ℕ) :
    ∃ e : Sec (Cech.H σ J q) ⊤ ≃+ (under M).H q, ∀ (s : Coeff S ⊤) x,
      e (s • x) = Sheaf.H.map (mult M (pull σ ⊤ s)) q (e x) := by
  obtain ⟨u,hu,hz,hs⟩ := compute J q
  obtain ⟨e,he⟩ := common_kernel _ _ (pointClass_onto σ J q) hu
    (fun x => (pointClass_zero σ J q x).trans (hz x).symm)
  refine ⟨e,fun s x => ?_⟩
  obtain ⟨y,rfl⟩ := pointClass_onto σ J q x
  rw [← pointClass_smul,he,he]
  exact hs (pull σ ⊤ s) y

/-- The comparison uses the action on Ext induced by multiplication in the
underlying abelian sheaf. The choice of a resolution has been fixed by mathlib. -/
def pointEquiv (c : ℂ →+* Coeff S ⊤) (M : SheafOfModules.{0} R) (q : ℕ) :
    let _ := Module.compHom (Sec (((direct σ).rightDerived q).obj M) ⊤) c
    let _ := complexModule ((pull σ ⊤).comp c) M q
    Sec (((direct σ).rightDerived q).obj M) ⊤ ≃ₗ[ℂ] (under M).H q := by
  let J := injectiveResolution M
  let i := Cech.iso σ J q
  let L := ((direct σ).rightDerived q).obj M
  let N := Cech.H σ J q
  let v : Sec L ⊤ ≃+ Sec N ⊤ := {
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
  let e := (additive_comparison σ J q).choose
  let _ := Module.compHom (Sec L ⊤) c
  let _ := complexModule ((pull σ ⊤).comp c) M q
  refine { v.trans e with map_smul' := ?_ }
  intro a x
  change e (action i.hom ⊤ (c a • x)) = _
  rw [map_smul]
  exact (additive_comparison σ J q).choose_spec (c a) (v x)

theorem finite_of_direct (c : ℂ →+* Coeff S ⊤) (hc : Function.Surjective c)
    (q : ℕ) (h : (((direct σ).rightDerived q).obj M).IsFiniteType) :
    let _ := complexModule ((pull σ ⊤).comp c) M q
    FiniteDimensional ℂ ((under M).H q) := by
  let _ := Module.compHom (Sec (((direct σ).rightDerived q).obj M) ⊤) c
  let _ := complexModule ((pull σ ⊤).comp c) M q
  let _ := finite_sections h c hc
  exact Module.Finite.of_surjective (pointEquiv σ c M q).toLinearMap (pointEquiv σ c M q).surjective

end Oka.Grauert.Serre
