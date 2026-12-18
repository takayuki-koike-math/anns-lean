module

public import Oka.FibreTensorLift

/-! The sum of the lifted components equals the given transition as a sheaf map, prior to taking cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan AbPoint FlatLift
variable {Z : Type} [TopologicalSpace Z] {F U V G H : AbSheaf Z}
variable {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S}
variable {I K : Ideal R} {J L : Ideal S}
variable {q : ℕ} {D : Action R F q}
variable {x : F ⟶ U} {y : F ⟶ V} {d : U ⟶ V}
variable {u : BaseTensor.res φ (S ⧸ L) → (F ⟶ G)}
variable {v : BaseTensor.res φ (S ⧸ J) → (F ⟶ H)} {g : G ⟶ H}
variable (b : Factorization φ I J L)

theorem transition_sum (t : Stalks D u) (w : Stalks D v)
    (hx : x ≫ d = y) (hg : ∀ s : S, u (FlatLift.project φ L s) ≫ g = v (FlatLift.project φ J s))
    (a : Fin b.rank → (G ⟶ U)) (c : Fin b.rank → (V ⟶ H))
    (ha : ∀ i, ∀ s : S, u (FlatLift.project φ L s) ≫ a i = D.scalar (b.weight i s) ≫ x)
    (hc : ∀ i, y ≫ c i = v (FlatLift.project φ J (b.coeff i))) :
    ∑ i, a i ≫ d ≫ c i = g := by
  apply t.hom_ext
  intro z
  obtain ⟨s,rfl⟩ := project_onto φ L z
  rw [hg,b.decompose,w.sum,Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Category.assoc,ha,Category.assoc,← Category.assoc x,hx,hc,w.smul]

theorem lift_transition [Module.Finite R (BaseTensor.res φ (S ⧸ L))]
    (t : Stalks D u) (w : Stalks D v)
    (r : Reduction D I x) (r' : Reduction D K y) (h : ∀ z ∈ K, φ z ∈ J)
    (hx : x ≫ d = y) (hg : ∀ s : S, u (FlatLift.project φ L s) ≫ g = v (FlatLift.project φ J s)) :
    ∃ (a : Fin b.rank → (G ⟶ U)) (c : Fin b.rank → (V ⟶ H)),
      (∀ i, ∀ s : S, u (FlatLift.project φ L s) ≫ a i = D.scalar (b.weight i s) ≫ x) ∧
      (∀ i, y ≫ c i = v (FlatLift.project φ J (b.coeff i))) ∧
      ∑ i, a i ≫ d ≫ c i = g := by
  obtain ⟨a,ha⟩ := input b t r
  obtain ⟨c,hc⟩ := output b w r' h
  exact ⟨a,c,ha,hc,transition_sum b t w hx hg a c ha hc⟩
end Oka.Grauert.FibreTensor
