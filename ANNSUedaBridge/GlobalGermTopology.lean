module

public import ANNSUedaBridge.GlobalTopologicalParts

/-! # ANNS IV.3.2 and IV.3.7, degree zero. The final locally convex topology from all open neighborhoods -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
open JetSystem
open scoped ANNS.ChapterIV.SmoothCurve.Line.GlobalJet
namespace GlobalSections

open Line.GlobalJet
variable (C)


open scoped Functions
set_option maxHeartbeats 150000
abbrev Around (C : Set X) := {U : Opens X // C ⊆ U}
abbrev Source (D : Around C) := Functions.space D.val

def leg (D : Around C) : Source C D →ₗ[ℂ] Along C where
  toFun f := ofOpen D.property (Functions.lift f.val) (Functions.regular f)
  map_add' f g := GlobalSections.ext fun y => Functions.stalk_add f g (D.property y.property)
  map_smul' z f := GlobalSections.ext fun y => Functions.stalk_smul z f (D.property y.property)

theorem leg_restrict (D E : Around C) (l : E.val ≤ D.val) (f : Source C D) :
    leg C E (Functions.restrictMap l f) = leg C D f :=
  GlobalSections.ext fun y => Functions.restricted_stalk l f (E.property y.property)

theorem leg_onto [T2Space X] (hc : IsCompact C) (x : Along C) :
    ∃ D, ∃ f : Source C D,leg C D f = x := by
  obtain ⟨D,g,f,hf,rfl⟩ := GlobalSections.realize hc x
  refine ⟨⟨D,g⟩,Functions.ofFunction D f hf,GlobalSections.ext fun y => ?_⟩
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [D.isOpen.mem_nhds (g y.property)] with z hz
  exact Functions.value (Functions.ofFunction D f hf) hz


def test : {p : Seminorm ℂ (Along C) // ∀ D,Continuous fun x : Source C D => p (leg C D x)} →
    Seminorm ℂ (Along C) := Subtype.val

@[instance_reducible] def natural : TopologicalSpace (Along C) :=
  (SeminormFamily.moduleFilterBasis (test C)).topology

theorem defines : let _ := natural C; WithSeminorms (test C) := by
  let _ := natural C
  exact ⟨rfl⟩

theorem group : let _ := natural C; IsTopologicalAddGroup (Along C) := by
  let _ := natural C
  exact (defines C).isTopologicalAddGroup

theorem convex : let _ := natural C; PolynormableSpace ℂ (Along C) := by
  let _ := natural C
  exact (defines C).toPolynormableSpace

theorem leg_continuous (D : Around C) :
    let _ := natural C; Continuous (leg C D) := by
  let _ := natural C
  refine (defines C).continuous_of_continuous_comp (𝕝 := ℂ) (E := ↥(Source C D))
    (τ₁₂ := RingHom.id ℂ) (leg C D) ?_
  intro p
  exact p.property D

theorem natural_iff {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [PolynormableSpace ℂ F] (f : Along C →ₗ[ℂ] F) :
    let _ := natural C
    Continuous f ↔ ∀ D,Continuous (f.comp (leg C D)) := by
  let _ := natural C
  refine ⟨fun t i => t.comp (leg_continuous C i),fun t => ?_⟩
  let _ := group C
  let q := PolynormableSpace.withSeminorms ℂ F
  apply q.continuous_of_continuous_comp
  intro p
  exact (defines C).continuous_seminorm
    ⟨(p.val.comp f : Seminorm ℂ (Along C)),fun i => (q.continuous_seminorm p).comp (t i)⟩

end GlobalSections
end
end ANNS.ChapterIV.JetTopology
