module

public import Oka.FormalFibreDetection

/-! The vanishing of all higher direct-image stalks is detected by a single pair of infinitesimal neighbourhoods. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable (M) (z : Coeff S ⊤) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open OnFibre
variable [T2Space X] [T1Space Y]
variable (a : Atlas A) (hp : ZeroOnlyAt D z p)
variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)


include a b hp hf hM

/-- The gap in the finite extension test works for all orders and degrees at once. -/
theorem uniform_extension :
    ∃ r : ℕ, ∀ l ≥ r, ∀ q n : ℕ,
      (restrictions u M z q c p l n).range = extendable u M z q c p n := by
  obtain ⟨d,k,h⟩ := Principal.uniform_window u M z c p a b hf hM
  refine ⟨d+k,fun l hl q n => le_antisymm ?_ (extendable_le u M z q c p l n)⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ l by omega)
  exact (range_of_images u M z q c p a hp (d+t) n
    ((h q).2 t (by omega) n).le).trans (range_le u M z q c p a hp n)

/-- A single pair of infinitesimal neighbourhoods tests all the higher
direct-image stalks at this point. No regularity of the parameter is assumed. -/
theorem uniform_detection (hz : value D z p = 0) :
    ∃ d r : ℕ, ∀ l ≥ r, ∀ q : ℕ,
      restrictions u M z q c p l (d+1) = 0 ↔ p ∉ moduleSupport (Parameter.image u M q) := by
  obtain ⟨d,hd⟩ := Principal.kernel_bound u M z c p a hf hM
  obtain ⟨r,hr⟩ := uniform_extension u M z c p a hp b hf hM
  refine ⟨d,r,fun l hl q => ?_⟩
  rw [← LinearMap.range_eq_bot,hr l hl q,extendable_eq u M z q c p a hp b hf hM,
    LinearMap.range_eq_bot]
  exact detect_change u M z q c p a hp b hz (grauert_on_support u a b hf hM q).1 (hd q)

theorem vanishing_iff (hz : value D z p = 0) :
    p ∉ moduleSupport (Parameter.image u M q) ↔ Subsingleton (sections u M z q c p) := by
  constructor
  · intro e
    apply _root_.subsingleton_of_forall_eq 0
    intro x
    refine Subtype.ext (funext fun n => ?_)
    have h := (mem_extendable u M z q c p n (x.val n)).mpr ⟨x,rfl⟩
    rw [extendable_eq u M z q c p a hp b hf hM,change,zero_of_off u M z q c p e,
      LinearMap.comp_zero,LinearMap.range_zero,Submodule.mem_bot] at h
    exact h
  · intro h
    obtain ⟨d,r,hr⟩ := uniform_detection u M z c p a hp b hf hM hz
    obtain ⟨s,hs⟩ := uniform_extension u M z c p a hp b hf hM
    apply (hr (max r s) (le_max_left _ _) q).mp
    rw [← LinearMap.range_eq_bot,hs _ (le_max_right _ _)]
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (mem_extendable u M z q c p _ x).mp hx
    rw [h.elim y 0]
    exact Submodule.zero_mem _

end Oka.Grauert.FormalFibre
