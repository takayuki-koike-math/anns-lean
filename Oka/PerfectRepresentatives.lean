module

public import Oka.PerfectEvaluation

/-! Map cycles of the evaluated finite complex to classes of the original complex. Only the action through the constant scalars is needed for the target. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R k : Type} [CommRing R] [Field k] {I J K : Type}
variable {c : k →+* R} {ε : R →+* k}
variable {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}
variable {a : (I → k) →ₗ[k] (J → k)} {b : (J → k) →ₗ[k] (K → k)}
variable {C : Cochains R} {j : ℕ} {T : Type} [AddCommGroup T] [Module k T]
variable {F : Block C j I J} {G : Block C (j+1) J K}

structure Classes (C : Cochains R) (j : ℕ) (c : k →+* R)
    (T : Type) [AddCommGroup T] [Module k T] where
  cl : (C.d (j+1)).ker →+ T
  scales : ∀ (r : k) x, cl (c r • x) = r • cl x
  onto : Function.Surjective cl
  exact : ∀ x, cl x = 0 ↔ ∃ y, C.d j y = x.val

theorem Kills.constant (h : ε.comp c = RingHom.id k) (w : Kills (RingHom.ker ε) G)
    (v : J → R) : G.lift (sendRow c (sendRow ε v)) = G.lift v :=
  w.eq (residue_eq.mpr (evaluate_constant h _))

variable (h : ε.comp c = RingHom.id k) (r : Ready (RingHom.ker ε) C (j+1) G)
variable (u : Evaluates ε G.out b)

def representative (h : ε.comp c = RingHom.id k) (r : Ready (RingHom.ker ε) C (j+1) G)
    (u : Evaluates ε G.out b) (x : b.ker) : (C.d (j+1)).ker :=
  ⟨G.lift (sendRow c x.val),r.cycle ((u.ker _).mpr
    (by rw [evaluate_constant h]; exact x.property))⟩

variable (D : Classes C j c T)

def realize (h : ε.comp c = RingHom.id k) (r : Ready (RingHom.ker ε) C (j+1) G)
    (u : Evaluates ε G.out b) (D : Classes C j c T) : b.ker →ₗ[k] T where
  toFun := fun x => D.cl (representative h r u x)
  map_add' := by
    intro x y
    rw [← map_add]
    apply congrArg D.cl
    apply Subtype.ext
    change G.lift (sendRow c (x.val + y.val)) =
      G.lift (sendRow c x.val) + G.lift (sendRow c y.val)
    rw [send_add,map_add]
  map_smul' := by
    intro z x
    change D.cl _ = z • D.cl _
    rw [← D.scales]
    apply congrArg D.cl
    apply Subtype.ext
    change G.lift (sendRow c (z • x.val)) = c z • G.lift (sendRow c x.val)
    rw [send_smul,map_smul]

theorem realize_apply (x : b.ker) : realize h r u D x = D.cl (representative h r u x) := rfl
end Oka.Grauert.Perfect
