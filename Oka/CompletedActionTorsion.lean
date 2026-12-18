module

public import Oka.CompletedActionApproximation

/-! Canonical action on a module annihilated by a power. Linear maps of such modules automatically respect the action. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CompletedAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {K H L : Type} [CommRing K] [AddCommGroup H] [Module K H]
variable [AddCommGroup L] [Module K L] (J : Ideal K) {n m : ℕ}

variable (h : J ^ n ≤ Module.annihilator K H)

def via : K ⧸ J ^ n →+* Module.End K H :=
  Ideal.Quotient.lift _ (algebraMap K (Module.End K H)) (fun _ ha => by
    ext x
    exact Module.mem_annihilator.mp (h ha) x)

@[instance_reducible] def torsion : Module (AdicCompletion J K) H :=
  Module.compHom H ((via J h).comp (AdicCompletion.evalₐ J n).toRingHom)

theorem act {z : AdicCompletion J K} {a : K} (e : Represents J z a n) (x : H) :
    let _ := torsion J h
    z • x = a • x := by
  change (via J h (AdicCompletion.evalₐ J n z)) x = a • x
  rw [e.eval]
  rfl

theorem honest (a : K) (x : H) :
    let _ := torsion J h
    (AdicCompletion.of J K a) • x = a • x :=
  act J h (a := a) (z := AdicCompletion.of J K a) rfl x

theorem linear (g : J ^ m ≤ Module.annihilator K L) (f : H →ₗ[K] L)
    (z : AdicCompletion J K) (x : H) :
    let _ := torsion J h
    let _ := torsion J g
    f (z • x) = z • f x := by
  let _ := torsion J h
  let _ := torsion J g
  obtain ⟨a,ha⟩ := represents J z (max n m)
  exact (congrArg f (act J h (ha.down (le_max_left _ _)) x)).trans
    ((map_smul f a x).trans (act J g (ha.down (le_max_right _ _)) (f x)).symm)

theorem compare (f : (H ⧸ (J ^ n • ⊤ : Submodule K H)) →ₗ[K] L)
    (g : J ^ n ≤ Module.annihilator K L)
    (z : AdicCompletion J K) (x : AdicCompletion J H) :
    let _ := torsion J g
    f ((z • x).val n) = z • f (x.val n) := by
  let _ := torsion J g
  obtain ⟨a,ha⟩ := represents J z n
  exact (congrArg f (ha.action x)).trans
    ((map_smul f a _).trans (act J g ha _).symm)
end Oka.Grauert.CompletedAction
