module

public import ANNS.ChapterI.MonoCriterion

/-! # The universal covering as a regular suspension
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Flat.PathAtlas

open AlgebraicTopology Path.Homotopic.Quotient
variable {X ι : Type*} [TopologicalSpace X] {b : X} (T : PathAtlas b ι)
  [LocallyPathConnectedSpace X]

omit [LocallyPathConnectedSpace X] in
theorem compare_discrete {G F : Type*} [Group G] [TopologicalSpace G]
    [MulAction G F] [FaithfulSMul G F] [TopologicalSpace F] [ContinuousSMul G F]
    [DiscreteTopology F] (c : Cocycle ι X G) (h : c.IsFlat) (i : ι) (hi : b ∈ c.U i) :
    c.annsMonodromy (F := F) i hi = c.flatMonodromy (F := F) h i hi := by
  ext a
  obtain ⟨γ,rfl⟩ := loop_rep a
  obtain ⟨n,t,j,h₀,h₁,hj,hj',ht,hs⟩ := subdivide c i hi γ
  subst i
  exact (c.faithful_product (F := F) γ t j n h₀ h₁ hj' hi ht hs).trans
    (c.flatMonodromy_product h γ t j n h₀ h₁ hj' hi ht hs).symm

abbrev Deck (b : X) := DiscreteCopy (Loop b)

def identityRep (b : X) : Rep b (Deck b) := (discreteGroupEquiv (Loop b)).symm.toMonoidHom

abbrev universalDatum := T.suspension (identityRep b)
abbrev Cover := T.universalDatum.TotalSpace (F := Deck b)
abbrev project : T.Cover → X := T.universalDatum.projection

theorem covering : IsCoveringMap T.project := T.universalDatum.isCoveringMap_projection

abbrev coord : ↥(T.project ⁻¹' {b}) ≃ Deck b :=
  T.universalDatum.fiberCoordinate (T.cover b).choose (T.cover b).choose_spec

def origin : ↥(T.project ⁻¹' {b}) := T.coord.symm 1

theorem based_transport (a : Paths b b) (v : ↥(T.project ⁻¹' {b})) :
    T.coord (T.covering.monodromy a v) =
      WithTopology.toTopology ⊥ (MulOpposite.op (MulOpposite.op (FundamentalGroup.fromPath a))) *
        T.coord v := by
  let i := (T.cover b).choose
  have hi : b ∈ T.U i := (T.cover b).choose_spec
  have he := (compare_discrete (F := Deck b) T.universalDatum (T.flat _) i hi).trans
    (T.realize _ _ _ hi)
  have h := T.universalDatum.monodromyRepresentation_transport (F := Deck b) i hi
    (FundamentalGroup.fromPath a) v
  change T.coord (T.covering.monodromy a v) =
    T.universalDatum.annsMonodromy (F := Deck b) i hi
      (MulOpposite.op (MulOpposite.op (FundamentalGroup.fromPath a))) * T.coord v at h
  rw [he] at h
  exact h

theorem monodromy_bijective :
    Bijective (fun a : Paths b b ↦ T.covering.monodromy a T.origin) := by
  have ho : T.coord T.origin = 1 := T.coord.apply_symm_apply _
  constructor
  · intro a a' h
    have e := congrArg T.coord h
    change T.coord (T.covering.monodromy a T.origin) =
      T.coord (T.covering.monodromy a' T.origin) at e
    rw [T.based_transport,T.based_transport,ho,mul_one,mul_one] at e
    exact congrArg (fun z : Deck b ↦ z.ofTopology.unop.unop.asHom) e
  · intro z
    refine ⟨(T.coord z).ofTopology.unop.unop.asHom,T.coord.injective ?_⟩
    rw [T.based_transport,ho,mul_one]
    rfl

theorem universal [PathConnectedSpace X] : SimplyConnectedSpace T.Cover :=
  simplyConnected_of_bijective T.covering T.origin T.monodromy_bijective

end ANNS.CousinData.Flat.PathAtlas
