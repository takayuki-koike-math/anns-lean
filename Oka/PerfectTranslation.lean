module

public import Oka.PerfectScalars

/-! Termwise semilinear equivalences transport cochain frames, including the convention in degree zero. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open RingTheory.Sequence
variable {R : Type} [CommRing R] {I J K L : Type}
variable {S : Type} [CommRing S] {C : Cochains R} {E : Cochains S} {j : ℕ}
variable {φ : R ≃+* S}

structure Translation (φ : R ≃+* S) (C : Cochains R) (E : Cochains S) where
  atTerm : ∀ i, C.X i ≃+ E.X i
  smul : ∀ i t x, atTerm i (t • x) = φ t • atTerm i x
  comm : ∀ i x, atTerm (i+1) (C.d i x) = E.d i (atTerm i x)

namespace Translation

variable (u : Translation φ C E)

theorem left (i : ℕ) (x : C.X (i-1)) :
    u.atTerm i (C.left i x) = E.left i (u.atTerm (i-1) x) := by
  cases i with
  | zero => rfl
  | succ i => exact u.comm i x

def translate (F : Block C j I J) : Block E j I J where
  finite := F.finite
  lift := {
    toFun := fun a => u.atTerm j (F.lift (sendRow φ.symm.toRingHom a))
    map_add' := by
      intro a b
      rw [send_add,map_add,map_add]
    map_smul' := by
      intro t a
      rw [send_smul,map_smul,u.smul]
      simp }
  out := transport φ F.out

theorem lift (F : Block C j I J) (a : I → R) :
    (u.translate F).lift (sendRow φ.toRingHom a) = u.atTerm j (F.lift a) := by
  change u.atTerm j (F.lift (sendRow φ.symm.toRingHom (sendRow φ.toRingHom a))) = _
  rw [send_inv]

theorem out (F : Block C j I J) (a : I → R) :
    (u.translate F).out (sendRow φ.toRingHom a) = sendRow φ.toRingHom (F.out a) :=
  transport_send φ F.out a

theorem blank (j : ℕ) : u.translate (Block.blank C j) = Block.blank E j := by
  have e : transport φ (0 : (Empty → R) →ₗ[R] (Empty → R)) = 0 := Subsingleton.elim _ _
  simp only [translate,Block.blank,e]
  congr 1
  apply LinearMap.ext
  intro x
  exact map_zero (u.atTerm j)
end Translation
end Oka.Grauert.Perfect
