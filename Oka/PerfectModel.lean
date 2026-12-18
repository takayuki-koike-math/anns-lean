module

public import Oka.PerfectCycles

/-! The same pair of matrices at every infinitesimal step. A model gives the group at the middle term, in cohomological degree j. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open RingTheory.Sequence
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}

def Presents (C : Cochains R) (j : ℕ) (P : Ideal R)
    (A : (I → R) →ₗ[R] (J → R)) (B : (J → R) →ₗ[R] (K → R)) : Prop :=
  ∃ (F : Block C j I J) (G : Block C (j+1) J K),
    F.out = A ∧ G.out = B ∧ Step P F G ∧ Ready P C (j+1) G

theorem Presents.sq (h : Presents C j P A B) (a : I → R) : B (A a) = 0 := by
  obtain ⟨_,_,rfl,rfl,s,_⟩ := h
  exact s.square a

theorem Presents.reduce (h : Presents C j P A B) {e : Arrow C E}
    (r : Reduction P t e) : Presents E j (P ⊔ Ideal.span {t}) A B := by
  obtain ⟨F,G,rfl,rfl,s,w⟩ := h
  exact ⟨F.push e,G.push e,rfl,rfl,r.step s w,r.ready w⟩

inductive Reduces (C : Cochains R) (P : Ideal R) : Cochains R → Ideal R → Prop
  | refl : Reduces C P C P
  | snoc {E E' : Cochains R} {Q : Ideal R} {t : R} {e : Arrow E E'}
      (r : Reduces C P E Q) (a : Reduction Q t e) :
      Reduces C P E' (Q ⊔ Ideal.span {t})

theorem Presents.transfer (h : Presents C j P A B) {Q : Ideal R} (r : Reduces C P E Q) :
    Presents E j Q A B := by
  induction r with
  | refl => exact h
  | snoc _ a ih => exact ih.reduce a

theorem Reduces.append {Q N : Ideal R} {E' : Cochains R} (h : Reduces C P E Q)
    (r : Reduces E Q E' N) : Reduces C P E' N := by
  induction r with
  | refl => exact h
  | snoc _ a ih => exact .snoc ih a
end Oka.Grauert.Perfect
