module

public import Oka.OpenClosedExtension
public import Oka.AdicSupportedDegree

/-! Vanishing in high degrees localizes in the base. For coefficients carried by the central fibre it also descends through extension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Locality
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter Stein.Open Adic
variable (M) (q : ℕ) (U : Opens Y) (x : U)



theorem dimension_of_open (h :
    AtMost (openLift u U) q x (moduleSupport (Open.restrict (pre f U) M))) :
    AtMost u q x.val (moduleSupport M) := by
  intro i hi N hZ hN
  rw [← image_support u U x]
  exact h i hi _ (fun y hy => (open_support (pre f U) y M).mpr
    (hZ ((open_support (pre f U) y N).mp hy))) (Open.coherent _ hN)

theorem extended_image (K : SheafOfModules.{0} (Open.ring (pre f U) R)) :
    x ∈ moduleSupport (Parameter.image (openLift u U) K q) ↔
      x.val ∈ moduleSupport (Parameter.image u (pushOpen (pre f U) K) q) := by
  have e : Parameter.image (openLift u U)
      (Open.restrict (pre f U) (pushOpen (pre f U) K)) q ≅ Parameter.image (openLift u U) K q :=
    ((direct (openLift u U).σ).rightDerived q).mapIso (extensionIso (pre f U) K)
  rw [← support_iso e,image_support]

theorem fibre_bound (K : SheafOfModules.{0} (Open.ring (pre f U) R))
    (hs : moduleSupport K ⊆ moduleSupport (Open.restrict (pre f U) M) ∩ Fiber (part f U) x) :
    moduleSupport K ⊆ Subtype.val ⁻¹' (moduleSupport M ∩ Fiber f x.val) := by
  intro y hy
  exact ⟨support_restrict M _ (hs hy).1,congrArg Subtype.val (hs hy).2⟩

theorem contains_fibre : moduleSupport M ∩ Fiber f x.val ⊆ pre f U := by
  intro y hy
  change f y ∈ U
  rw [show f y = x.val from hy.2]
  exact x.property

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T1Space Y]
variable (a : Atlas A)

include a in
theorem fibre_dimension
    (h : AtMost u q x.val (moduleSupport M ∩ Fiber f x.val)) :
    AtMost (openLift u U) q x
      (moduleSupport (Open.restrict (pre f U) M) ∩ Fiber (part f U) x) := by
  intro i hi K hZ hK
  have hF : IsClosed (Fiber f x.val) :=
    (isClosed_singleton (x := x.val)).preimage f.hom.continuous
  have he := (support_closed M).inter hF
  have hv := fibre_bound M U x K hZ
  rw [extended_image u i U x K]
  exact h i hi _ (pushOpen_bound _ _ he hv)
    (pushOpen_coherent _ _ T a he (contains_fibre M U x) hv hK)

end Oka.Grauert.Locality
