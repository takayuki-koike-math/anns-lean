module

public import Oka.FormalLiftsTransport

/-! A single order suffices for arbitrary proper local ideals if the obstruction stalk is finite dimensional. No requirement that the equations cut out a point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {I : Ideal (stalk S p)} (P : Equations S p I)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)

include a b hf hM hk hN

theorem ideal_order (hi : I ≤ maximal D p) (n : ℕ) :
    ∃ r : ℕ, ∀ j ≥ r, ∀ (q : ℕ) (v : E u q c p N), LocalTest u w q c p P v j →
      ∃ x, InPower c p (maximal D p) (Parameter.image u N q) n (v - pushMap u q c p w x) := by
  let _ := P.U.isOpen.locallyCompactSpace
  let _ := (pre f P.U).isOpen.locallyCompactSpace
  obtain ⟨r,e⟩ := ideal_approximation (openLift u P.U) (cut (f := f) w P.U)
    (subScalars P.U c) P.x P.list (sub_atlas a (pre f P.U)) (sub_atlas b P.U)
    (hf.restrict P.U) (Open.coherent _ hM) (hk.restrict P.U) (Open.coherent _ hN) n
  refine ⟨r,fun j hj q v h => ?_⟩
  obtain ⟨x,hx⟩ := e j hj q _ h
  obtain ⟨y,rfl⟩ := (germOpen u M q c p P).surjective x
  have hm : v - pushMap u q c p w y ∈ filtration u N q c p I n := by
    rw [mem_filtration u N q c p P,map_sub,germ_open]
    let _ := StalkRing.ring (openThick D P.U) P.x
    let _ := structureAt (subScalars P.U c) (localImage u N q P.U) P.x
    apply (mem_germIdeal (subScalars P.U c) (localImage u N q P.U) P.x (openThick D P.U) _ _).mp
    rw [germIdeal_power P.x (openThick D P.U) P.list n]
    exact hx
  let _ := StalkRing.ring D p
  let _ := structureAt c (Parameter.image u N q) p
  refine ⟨y,?_⟩
  unfold InPower
  exact Submodule.smul_mono (pow_le_pow_left' hi n) le_rfl hm

theorem local_order (hi : I ≤ maximal D p)
    (hd : FiniteDimensional ℂ (G c (obstruction u w q) p)) :
    ∃ r : ℕ, ∀ n ≥ r, ∀ v : E u q c p N,
      (∃ x, pushMap u q c p w x = v) ↔ LocalTest u w q c p P v n := by
  obtain ⟨r,e⟩ := ideal_order u w c p P a b hf hM hk hN hi (size u w q c p)
  refine ⟨r,fun n hn v => ⟨fun h => ?_,fun h => ?_⟩⟩
  · obtain ⟨x,hx⟩ := (image_iff u w q c p P v).mp h
    exact modulo_image _ _ _ _ _ _ _ hx n
  · obtain ⟨x,hx⟩ := e n hn q v h
    exact sufficient u w q c p a b hf hM hk hN hd le_rfl v hx
end Oka.Grauert.FormalLifts
