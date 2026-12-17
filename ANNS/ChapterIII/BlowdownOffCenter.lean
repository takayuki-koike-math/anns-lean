module

public import ANNS.ChapterIII.ProjectiveLift
public import ANNS.ChapterIII.VectorSpaceAtlas

/-! # ANNS III.2.15. Biholomorphism off the center and the one-dimensional case. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open ANNS.Projective Atlas ProjectiveAtlas HolBundle Bundle
open scoped LinearAlgebra.Projectivization Bundle

namespace Tautological

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {p : ℙ ℂ E}

variable (b : E ≃L[ℂ] H (n+1))

def punctured (E : Type) [NormedAddCommGroup E] : Opens E :=
  ⟨{0}ᶜ,isClosed_singleton.isOpen_compl⟩

def complement : Opens (Total b) :=
  ⟨beta b ⁻¹' {0}ᶜ,isClosed_singleton.isOpen_compl.preimage (continuous_beta b)⟩

theorem beta_hol : (structureAtlas b).Regular (via b) (beta b) :=
  fun z ↦ (via_regular b).mpr (good_beta b z)

def puncturedIso : ((structureAtlas b).openAtlas (complement b)).Biholo
    ((via b).openAtlas (punctured E)) where
  e := {
    toFun z := ⟨beta b z.val,z.property⟩
    invFun v := ⟨lift b v.val v.property,v.property⟩
    left_inv z := Subtype.ext (lift_beta b z.val z.property)
    right_inv _ := rfl }
  hol z := (into_open (s := fun u : complement b ↦ beta b u.val) (fun _ ↦ rfl)).mpr
    ((beta_hol b _).comp ((open_embedding _ _).immersion.regular z))
  inv v := by
    apply (into_open (s := fun u : punctured E ↦ lift b u.val u.property) (fun _ ↦ rfl)).mpr
    exact lift_regular b ((via_regular b).mp ((open_embedding _ _).immersion.regular v))
      v.property (Eventually.of_forall fun _ ↦ rfl)

def curveIso (b : E ≃L[ℂ] H 1) :
    (structureAtlas b).Biholo (via b) := by
  let p := point (frame b 0) 0
  let := ProjectiveAtlas.zero_point
  have unique (q : ℙ ℂ E) : p = q :=
    (ANNS.Projective.congr b).injective (Subsingleton.elim _ _)
  have hm (v : E) : v ∈ p.submodule := by
    by_cases hv : v = 0
    · rw [hv]
      exact p.submodule.zero_mem
    rw [unique (Projectivization.mk ℂ v hv)]
    exact mem_line _ _
  refine {
    e := {
      toFun := beta b
      invFun v := insert b p v (hm v)
      left_inv z := ext b (unique (line b z)) rfl
      right_inv _ := rfl }
    hol := beta_hol b
    inv := fun v ↦ (regular_iff b).mpr ⟨?_,via_good b v⟩ }
  change (via b).RegularAt (atlas b) (fun _ ↦ p) v
  exact (regularAt_iff (A := via b) (F := fun _ ↦ p) (x := v) ((atlas b).admits_chart p) ((atlas b).mem p)).mpr
    ⟨continuousAt_const,fun _ ↦ good_const _⟩

end Tautological

end ANNS.ChapterIII.ComplexGeometry
