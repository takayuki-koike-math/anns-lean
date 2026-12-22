module

public import ANNSUedaBridge.FormalSpaceUnits

/-! # ANNS IV.2.18. Locality of the completed stalk detected at any one finite stage -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace FormalSpace
open JetStage


variable {A B : Opens J.base} {p : J.base}

abbrev Stalk (J : DefiningIdeal R) (p : J.base) :=
  (Model.presheaf J J.support).stalk p

def reduction (J : DefiningIdeal R) (p : J.base) (n : ℕ) :
    Stalk J p →+* Jet (J.atPoint p.val) n :=
  (stalkEquiv J n p).toRingHom.comp (atStalk J n p)

theorem reduction_formula (a : Stalk J p) (n : ℕ) :
    reduction J p n a = level _ n ((Model.value J p).hom a) :=
  compare_finite J n p a

theorem reduction_entry (x : LocalRing R p.val) (n : ℕ) :
    reduction J p n (Model.entry J p x) = Tower.take _ n x :=
  analytic_projection J n p x

theorem reduction_onto (J : DefiningIdeal R) (p : J.base) (n : ℕ) :
    Surjective (reduction J p n) :=
  (stalkEquiv J n p).surjective.comp (projection_surjective J n p)

theorem local_reduction (J : DefiningIdeal R) (p : J.base) (n : ℕ) :
    IsLocalHom (reduction J p n) := by
  constructor
  intro a u
  have v := u.map (lower _ (Nat.zero_le n))
  rw [reduction_formula,compat,← reduction_formula] at v
  apply (local_atStalk J p).map_nonunit
  have e := v.map (stalkEquiv J 0 p).symm
  exact (show (stalkEquiv J 0 p).symm (reduction J p 0 a) = atStalk J 0 p a from
    (stalkEquiv J 0 p).symm_apply_apply _) ▸ e

theorem local_stalk (J : DefiningIdeal R) (p : J.base) : IsLocalRing (Stalk J p) := by
  let := jet_local J p 0
  let : Nontrivial (Stalk J p) := (reduction_onto J p 0).nontrivial
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  have u := IsLocalRing.isUnit_or_isUnit_one_sub_self (reduction J p 0 a)
  rw [← map_one (reduction J p 0),← map_sub] at u
  exact u.imp ((local_reduction J p 0).map_nonunit _) ((local_reduction J p 0).map_nonunit _)

theorem entry_local (J : DefiningIdeal R) (p : J.base) : IsLocalHom (Model.entry J p) := by
  constructor
  intro x u
  exact (take_local J p 0).map_nonunit _ ((reduction_entry (p:=p) x 0) ▸ u.map (reduction J p 0))

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
