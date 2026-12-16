module

public import Oka.LeraySupport
public import Oka.InfiniteSupportLocus

/-! The optimal global bound for cohomology with prescribed closed support equals the supremum of the fibre bounds over a Stein base. -/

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
variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B) (hf : ProperSupport f M) (hM : Coherent R M)

open CohomologicalDimension

def BoundedBy (R : TopCat.Sheaf RingCat.{0} (TopCat.of X)) (Z : Set X) (d : ℕ) : Prop :=
  ∀ q > d, ∀ N : SheafOfModules.{0} R, moduleSupport N ⊆ Z → Coherent R N →
    Subsingleton ((under N).H q)

include u a b H hf

theorem dimension_iff :
    BoundedBy R (moduleSupport M) q ↔ ∀ p : Y, relative M p a hf ≤ q := by
  constructor
  · intro h p
    apply (relative_le u M q p a b hf).mpr
    intro i hi N hZ hc
    have he := (empty_iff i u a b H (hf.mono hZ) hc).mp (h i hi N hZ hc)
    exact fun hx => (show p ∈ (∅ : Set Y) from he ▸ (show p ∈ moduleSupport (imageSheaf u.σ N i) from hx)).elim
  · intro h i hi N hZ hc
    apply (empty_iff i u a b H (hf.mono hZ) hc).mpr
    exact Set.eq_empty_of_forall_notMem fun p =>
      (relative_le u M q p a b hf).mp (h p) i hi N hZ hc

include hM in
theorem all_finite_iff :
    (∀ p : Y, (moduleSupport M ∩ Fiber f p).Finite) ↔
    ∀ N : SheafOfModules.{0} R, moduleSupport N ⊆ moduleSupport M → Coherent R N →
      Subsingleton ((under N).H 1) := by
  constructor
  · intro h N hZ hc
    apply (empty_iff 1 u a b H (hf.mono hZ) hc).mpr
    exact Set.eq_empty_of_forall_notMem fun p =>
      SupportedFibres.vanishing u M p a b hf (h p) 1 Nat.one_pos N hZ hc
  · intro h p
    apply (SupportedFibres.degree_one u M p a b hf hM).mpr
    intro N hZ hc
    have he := (empty_iff 1 u a b H (hf.mono hZ) hc).mp (h N hZ hc)
    change p ∉ moduleSupport (imageSheaf u.σ N 1)
    rw [he]
    exact notMem_empty _

theorem attained (p : Y) (hne : (moduleSupport M ∩ Fiber f p).Nonempty) :
    ∃ L : SheafOfModules.{0} R, moduleSupport L ⊆ moduleSupport M ∩ Fiber f p ∧
      Coherent R L ∧ Nontrivial ((under L).H (relative M p a hf)) := by
  obtain ⟨K,hK,_,hk,hp⟩ := sharp u M p a b hf hne
  let L := (Layers.forget T).obj K
  have he : moduleSupport L ⊆ moduleSupport M ∩ Fiber f p := hK
  refine ⟨L,he,hk,not_subsingleton_iff_nontrivial.mp ?_⟩
  intro h
  have e := (empty_iff _ u a b H (hf.mono (he.trans inter_subset_left)) hk).mp h
  exact (Set.notMem_empty p) (e ▸ (show p ∈ moduleSupport (imageSheaf u.σ L _) from hp))
end Oka.Grauert.Leray
