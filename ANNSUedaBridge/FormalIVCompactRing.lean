module

public import ANNSUedaBridge.FormalIVPowers
public import ANNSUedaBridge.FormalIVNoetherian
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # ANNS IV.2.14. Noetherianity, adic completeness, and quotient formula for compatible sections -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

namespace Layers
variable {A : ℕ → Type*} [∀ n, CommRing (A n)] (D : Layers A)

/-- Only the finite generation of the ideal in the first infinitesimal
neighbourhood is needed to identify all higher powers. -/
theorem kernel (fg : (D.b 1).FG) (n : ℕ) :
    RingHom.ker (D.ev n) = D.ideal ^ (n+1) := (D.adic fg).2 (n+1)

def reduction (fg : (D.b 1).FG) (n : ℕ) : D.B ⧸ D.ideal ^ (n+1) ≃+* A n :=
  (Ideal.quotEquivOfEq (D.kernel fg n).symm).trans
    ((D.ev n).quotientKerEquivOfSurjective (D.ev_surjective n))

theorem reduction_mk (fg : (D.b 1).FG) (n : ℕ) (x : D.B) :
    D.reduction fg n (Ideal.Quotient.mk _ x) = D.ev n x := rfl

theorem complete (fg : (D.b 1).FG) : IsAdicComplete D.ideal D.B :=
  D.order.powers_complete (D.adic fg).2

theorem noetherian [IsNoetherianRing (A 0)] (fg : (D.b 1).FG) : IsNoetherianRing D.B := by
  have : IsNoetherianRing (D.B ⧸ D.ideal) :=
    isNoetherianRing_of_ringEquiv (A 0) ((D.ev 0).quotientKerEquivOfSurjective
      (D.ev_surjective 0)).symm
  exact D.order.noetherian (D.adic fg).2 (D.adic fg).1

/-- Ring-theoretic conclusions for the inverse system of finite-stage sections. -/
theorem compact_ring [IsNoetherianRing (A 0)] [IsNoetherianRing (A 1)] :
    IsNoetherianRing D.B ∧ IsAdicComplete D.ideal D.B ∧
      ∀ n, ∃ e : D.B ⧸ D.ideal ^ (n+1) ≃+* A n,
        ∀ x : D.B, e (Ideal.Quotient.mk _ x) = D.ev n x := by
  have g : (D.b 1).FG := IsNoetherian.noetherian _
  exact ⟨D.noetherian g,D.complete g,fun n => ⟨D.reduction g n,D.reduction_mk g n⟩⟩

end Layers

end ANNS.ChapterIV.SteinLimit
