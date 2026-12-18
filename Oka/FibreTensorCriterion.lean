module

public import Oka.FibreTensorDescent

/-! Cohomology with arbitrary finite-length coefficients, from one ideal reduction and residue-field surjectivity. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan AbPoint
variable {Z : Type} [TopologicalSpace Z] {F G L : AbSheaf Z}
variable {R : Type} [CommRing R] {E E' : Type}
variable [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
variable {q : ℕ} {P : AbSheaf Z ⥤ AddCommGrpCat.{0}}
open scoped TensorProduct

open IsLocalRing
variable [IsLocalRing R] {D : Action R F q} {G₀ : AbSheaf Z} {a : F ⟶ G₀}
variable {I : Ideal R} {b : F ⟶ L} {u : E → (F ⟶ G)}

theorem finite_length (f : Flat D) (r : Reduction D (maximalIdeal R) a)
    (s : Function.Surjective (Sheaf.H.map a q)) (m : Reduction D I b)
    (n : QuotientAt D.coh I b) (j : IsFiniteLength R (R ⧸ I))
    (t : ∀ z ∈ I, ∀ y : E, z • y = 0)
    (k : IsFiniteLength R E) (h : Stalks D u) : Realizes D.coh u := by
  obtain ⟨_,l,g,v,hl,hk,hv,⟨e,he⟩,hg⟩ := cover m n j t k h
  have := hv.epi h l g hg hl
  obtain ⟨w,hw,ew⟩ := kernel_stalks hv h f l g hg hl
  exact FibreTensor.descend l g hg hl e he h (generate f r s k h) ew (generate f r s hk hw)

theorem bijective (f : Flat D) (r : Reduction D (maximalIdeal R) a)
    (s : Function.Surjective (Sheaf.H.map a q)) (m : Reduction D I b)
    (n : QuotientAt D.coh I b) (j : IsFiniteLength R (R ⧸ I))
    (t : ∀ z ∈ I, ∀ y : E, z • y = 0)
    (k : IsFiniteLength R E) (h : Stalks D u) (p : E ⊗[R] D.coh.A →+ G.H q)
    (hp : ∀ y z, p (y ⊗ₜ[R] z) = Sheaf.H.map (u y) q (D.coh.e z)) :
    Function.Bijective p :=
  recognize D.coh (finite_length f r s m n j t k h) p hp
end Oka.Grauert.FibreTensor
