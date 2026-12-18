module

public import Oka.FibreTensorCriterion
public import Oka.FiniteLayerNilpotent

/-! Power reductions with generated residue cohomology suffice over a noetherian local ring. -/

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
variable [IsLocalRing R] [IsNoetherianRing R]
variable {D : Action R F q} {u : E → (F ⟶ G)}

theorem of_powers {a : F ⟶ L} (f : Flat D) (r : Reduction D (maximalIdeal R) a)
    (s : Function.Surjective (Sheaf.H.map a q))
    (powers : ∀ n : ℕ, ∃ (K : AbSheaf Z) (b : F ⟶ K),
      Reduction D (maximalIdeal R ^ n) b ∧ QuotientAt D.coh (maximalIdeal R ^ n) b)
    (k : IsFiniteLength R E) (h : Stalks D u) : Realizes D.coh u := by
  obtain ⟨n,hn⟩ := FiniteLayer.nilpotent k
  obtain ⟨_,_,m,t⟩ := powers n
  exact finite_length f r s m t (Flatness.quotient_length _ (n := n) le_rfl) hn k h
end Oka.Grauert.FibreTensor
