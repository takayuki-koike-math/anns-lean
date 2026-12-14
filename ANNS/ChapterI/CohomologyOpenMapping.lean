module

public import ANNS.ChapterI.StrongClosedTranspose

/-!
# Direct Fréchet and strict LF entry points for I.6.52(ii) and I.6.54

These wrappers discharge openness with the proved I.6.46. All ranges and
stages carry their actual inherited topologies.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace ANNS.TopologicalCohomology

variable {A B C : Type*}
variable [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
variable [AddCommGroup B] [Module ℂ B] [UniformSpace B] [IsUniformAddGroup B]
variable [PolynormableSpace ℂ B] [ContinuousSMul ℂ B]
variable [Module ℝ B] [IsScalarTower ℝ ℂ B] [ContinuousSMul ℝ B]
variable [AddCommGroup C] [Module ℂ C] [UniformSpace C] [IsUniformAddGroup C]
variable [PolynormableSpace ℂ C] [ContinuousSMul ℂ C] [T2Space C]
variable [Module ℝ C] [IsScalarTower ℝ ℂ C]

section Frechet
variable [CompleteSpace B] [FirstCountableTopology B]

omit [ContinuousSMul ℂ B] [PolynormableSpace ℂ C] in
/-- The relative-image form of I.6.46, with no separate openness hypothesis. -/
theorem rangeRestrict_open_frechet (g : B →L[ℂ] C)
    [CompleteSpace g.range] [FirstCountableTopology g.range] : IsOpenMap g.rangeRestrict := by
  let : IsUniformAddGroup g.range := g.range.toAddSubgroup.isUniformAddGroup
  let : ContinuousSMul ℝ g.range := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ B := (PolynormableSpace.withSeminorms ℂ B).toLocallyConvexSpace
  exact FrechetOpen.isOpenMap_frechet (g.rangeRestrict.restrictScalars ℝ) g.surjective_rangeRestrict

omit [ContinuousSMul ℂ B] in
/-- I.6.52(ii), Fréchet case: the natural comparison is bijective. -/
theorem iota_bijective_frechet (f : A →L[ℂ] B) (g : B →L[ℂ] C) (hfg : g.comp f = 0)
    [CompleteSpace g.range] [FirstCountableTopology g.range] : Bijective (iota f g hfg) :=
  iota_bijective_of_open f g hfg (rangeRestrict_open_frechet g)

/-- I.6.54, Fréchet case, in the actual strong-dual topology. -/
theorem strongTranspose_closed_frechet (g : B →L[ℂ] C)
    [CompleteSpace g.range] [FirstCountableTopology g.range] :
    IsClosed (Set.range (ContinuousLinearMap.precomp ℂ g :
      StrongDual ℂ C →L[ℂ] StrongDual ℂ B)) :=
  DualPair.strongTranspose_closed g (rangeRestrict_open_frechet g)

end Frechet

section StrictLF
variable (g : B →L[ℂ] C)
variable (S : ℕ → Submodule ℝ B) [∀ n, CompleteSpace (S n)]
  [∀ n, FirstCountableTopology (S n)] (hS : ∀ x : B, ∃ n, x ∈ S n)
variable (T : ℕ → Submodule ℝ g.range) [∀ n, CompleteSpace (T n)]
  [∀ n, FirstCountableTopology (T n)] (hTc : ∀ n, IsClosed (T n : Set g.range))
  (hT : ∀ y : g.range, ∃ n, y ∈ T n) (hfinal : StrictLF.IsFinal T)

include S hS T hTc hT hfinal

omit [ContinuousSMul ℂ B] [PolynormableSpace ℂ C] in
/-- The relative-image open mapping theorem for strict LF presentations. -/
theorem rangeRestrict_open_LF : IsOpenMap g.rangeRestrict := by
  let : IsUniformAddGroup g.range := g.range.toAddSubgroup.isUniformAddGroup
  let : ContinuousSMul ℝ g.range := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ B := (PolynormableSpace.withSeminorms ℂ B).toLocallyConvexSpace
  exact StrictLF.isOpenMap_surjective (g.rangeRestrict.restrictScalars ℝ)
    g.surjective_rangeRestrict S hS T hTc hT hfinal

omit [ContinuousSMul ℂ B] in
/-- I.6.52(ii), strict LF case, with openness discharged internally. -/
theorem iota_bijective_LF (f : A →L[ℂ] B) (hfg : g.comp f = 0) :
    Bijective (iota f g hfg) :=
  iota_bijective_of_open f g hfg (rangeRestrict_open_LF g S hS T hTc hT hfinal)

/-- I.6.54 for the strict LF source/range presentation. -/
theorem strongTranspose_closed_LF :
    IsClosed (Set.range (ContinuousLinearMap.precomp ℂ g :
      StrongDual ℂ C →L[ℂ] StrongDual ℂ B)) :=
  DualPair.strongTranspose_closed g (rangeRestrict_open_LF g S hS T hTc hT hfinal)

end StrictLF
end ANNS.TopologicalCohomology
