module

public import Oka.PointSections
public import Oka.CechDirectImage

/-! Sections of the homology sheaf of the pushed resolution over a point. The kernel is the global boundary group. -/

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



variable (J : InjectiveResolution M) (q : ℕ)

abbrev topSec (L : SheafOfModules.{0} R) :
    Sec (push σ L) ⊤ ≃+ Sec L ⊤ := upstairs σ L ⊤

abbrev pointClass : Sec (syz J q) ⊤ →+ Sec (Cech.H σ J q) ⊤ :=
  (action (Cech.π σ J q) ⊤).toAddMonoidHom.comp (topSec σ _).symm.toAddMonoidHom

omit [Nonempty Y] [Subsingleton Y] in
theorem pointClass_smul (s : Coeff S ⊤) (x : Sec (syz J q) ⊤) :
    pointClass σ J q (pull σ ⊤ s • x) = s • pointClass σ J q x :=
  map_smul (action (Cech.π σ J q) ⊤) s ((topSec σ _).symm x)

theorem pointClass_onto : Function.Surjective (pointClass σ J q) :=
  (onto_sections _ (Cech.lift_class σ J q)).comp (topSec σ _).symm.surjective

theorem pointClass_zero (x : Sec (syz J q) ⊤) :
    pointClass σ J q x = 0 ↔ Cech.Boundary J q x := by
  let y := (topSec σ (syz J q)).symm x
  change action (Cech.π σ J q) ⊤ y = 0 ↔ _
  constructor
  · intro h
    obtain ⟨p⟩ := ‹Nonempty Y›
    obtain ⟨V,i,hv,hb⟩ := (Cech.quotient_zero σ y).mp h p trivial
    have he := eq_top hv
    subst V
    rw [rst_id] at hb
    exact hb
  · exact fun h => Cech.global_boundary σ y h

theorem common_kernel {L D E : Type} [AddCommGroup L] [AddCommGroup D] [AddCommGroup E]
    (p : L →+ D) (u : L →+ E) (hp : Function.Surjective p) (hu : Function.Surjective u)
    (h : ∀ x, p x = 0 ↔ u x = 0) : ∃ e : D ≃+ E, ∀ x, e (p x) = u x := by
  choose s hs using fun y => hp y
  have he (x : L) : u (s (p x)) = u x := by
    rw [← sub_eq_zero,← map_sub,← h,map_sub,hs,sub_self]
  let a : D →+ E := {
    toFun y := u (s y)
    map_zero' := (h _).mp (hs _)
    map_add' := by
      intro y z
      obtain ⟨b,rfl⟩ := hp y
      obtain ⟨c,rfl⟩ := hp z
      rw [← map_add,he,he,he,map_add] }
  have hi : Function.Injective a := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    exact (hs y).symm.trans ((h _).mpr hy)
  have ho : Function.Surjective a := by
    intro z
    obtain ⟨x,rfl⟩ := hu z
    exact ⟨p x,he x⟩
  exact ⟨AddEquiv.ofBijective a ⟨hi,ho⟩,he⟩

end Oka.Grauert.Serre
