module

public import ANNS.ChapterIII.IntersectionComponents

/-! # ANNS III.2.142. A finite sum over the irreducible components, with resolution data explicit -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open Components
variable (c : Curve R Z) (h : IsComplexManifold R) (b : PureDim R 2)

/-- Choose a resolution separately for each global irreducible component. -/
abbrev Sources (R : LocRingSpC) (Z : Set R.space) :=
  ∀ P : components R Z, Integration.Source R P.val

def indices (c : Curve R Z) (h : IsComplexManifold R) : Finset (components R Z) :=
  let _ := finite_components c (example_2_31_i h)
  let _ := Fintype.ofFinite (components R Z)
  Finset.univ

theorem mem_indices (P : components R Z) : P ∈ indices c h := by
  let _ := finite_components c (example_2_31_i h)
  let _ := Fintype.ofFinite (components R Z)
  exact Finset.mem_univ P

include h in
theorem exists_sources (input : Resolution.DesingularizationInput) :
    Nonempty (Sources R Z) :=
  ⟨fun P => (Integration.source_of_resolution input (example_2_31_i h) P.property.1.1).some⟩

variable (r : Sources R Z)
def term (P : components R Z) : Branch R :=
  Branch.fromSource (r P) (example_2_31_i h) P.property.1.1 P.property.1.2.1
    (compact_component c P) (dim_prime h b (primeOf c h b P))

theorem term_range (P : components R Z) :
    range (term c h b r P).toFun = P.val := (r P).image P.property.1.1

theorem cover :
    (⋃ P ∈ indices c h,range (term c h b r P).toFun) = Z := by
  ext x
  have hv := Components.cover (example_2_31_i h) c.analytic
  conv_rhs => rw [← hv]
  simp only [Set.mem_iUnion,term_range,mem_indices,exists_prop, true_and,mem_sUnion]
  exact ⟨fun ⟨P,hP⟩ => ⟨P.val,P.property,hP⟩,fun ⟨P,hP,e⟩ => ⟨⟨P,hP⟩,e⟩⟩

/-- The integer in (199). No triangulation enters the definition. -/
def number : Picard.Classes R →+ ℤ :=
  ∑ P ∈ indices c h,(term c h b r P).degree

theorem number_eq (L : Picard.Classes R) :
    number c h b r L = ∑ P ∈ indices c h,(term c h b r P).degree L :=
  by
    unfold number
    induction indices c h using Finset.induction_on with
    | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
    | @insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,AddMonoidHom.add_apply,ih]

theorem number_c1 {L M : Picard.Classes R}
    (he : Picard.c1 (example_2_31_i h) L = Picard.c1 (example_2_31_i h) M) :
    number c h b r L = number c h b r M :=
  topological_invariant (example_2_31_i h) _
    ((Picard.c1_eq_iff (example_2_31_i h) L M).mp he)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection