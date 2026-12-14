module

public import ANNS.ChapterI.SmallSingularSubsetIso
public import ANNS.ChapterI.IntegralSimplicialCohomologyPrimitives
public import ANNS.ChapterI.IntegralCechSimplicialComplex

/-! # Exact singular columns on actual good-cover intersections

Positive exactness is obtained from mathlib's homotopy invariance and
the proved integer-chain dual comparison. Empty intersections are
handled directly, with no local comparison postulate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial Classical

namespace ANNS.Integral.SmallSingular
open ANNS.SmallSingular

universe u v w
variable (X : Type u) [TopologicalSpace X] {κ : Type v} (U : κ → Set X)
    (F : Type w) [AddCommGroup F]

def intersectionIso {q : ℕ} (t : Fin (q+1) → κ) :
    singular (⋂ i,U (t i)) ≅ (CechSimplicial.intersection (inSubset X ∘ U) t : SSet) :=
  ANNS.SmallSingular.intersectionIso X U t

def intersectionCohomologyEquiv {q : ℕ} (t : Fin (q+1) → κ) (p : ℕ) :
    SimplicialCochains.Cohomology (CechSimplicial.intersection (inSubset X ∘ U) t : SSet) F p ≃ₗ[ℤ]
      AlgebraicTopology.SingularCohomology (⋂ i,U (t i)) F p :=
  (SimplicialCochains.cohomologyIso F (intersectionIso X U t) p).trans
    (AlgebraicTopology.singularFunctionCohomologyEquiv (⋂ i,U (t i)) F p)

theorem intersection_primitive {q : ℕ} (t : Fin (q+1) → κ)
    (hU : (⋂ i,U (t i)).Nonempty → ContractibleSpace (⋂ i,U (t i))) (p : ℕ)
    (c : SimplicialCochains.Cochain (CechSimplicial.intersection (inSubset X ∘ U) t : SSet) F (p+1))
    (hc : SimplicialCochains.differential (CechSimplicial.intersection (inSubset X ∘ U) t : SSet)
      F (p+1) c=0) :
    ∃ b,SimplicialCochains.differential (CechSimplicial.intersection (inSubset X ∘ U) t : SSet) F p b=c := by
  by_cases hn : (⋂ i,U (t i)).Nonempty
  · let : ContractibleSpace (⋂ i,U (t i)) := hU hn
    let : Subsingleton (SimplicialCochains.Cohomology (singular (⋂ i,U (t i))) F (p+1)) :=
      AlgebraicTopology.singularFunctionCohomology_positive (⋂ i,U (t i)) F (p+1) (Nat.succ_ne_zero p)
    let : Subsingleton (SimplicialCochains.Cohomology
        (CechSimplicial.intersection (inSubset X ∘ U) t : SSet) F (p+1)) :=
      (SimplicialCochains.cohomologyIso F (intersectionIso X U t) (p+1)).injective.subsingleton
    exact SimplicialCochains.primitive_of_subsingleton _ F p c hc
  · let : IsEmpty (⋂ i,U (t i)) := ⟨fun x ↦ hn ⟨x.val,x.property⟩⟩
    have hz : c=0 := by
      apply (SimplicialCochains.cochainIso F (intersectionIso X U t) (p+1)).injective
      rw [map_zero]
      exact AlgebraicTopology.singular_function_empty (⋂ i,U (t i)) F (p+1) _
    exact ⟨0,(map_zero _).trans hz.symm⟩

theorem column_primitive (q : ℕ)
    (hU : ∀ t : Fin (q+1) → κ,(⋂ i,U (t i)).Nonempty → ContractibleSpace (⋂ i,U (t i)))
    (p : ℕ) (c : CechSimplicial.Cochain (inSubset X ∘ U) F (p+1) q)
    (hc : CechSimplicial.differential (inSubset X ∘ U) F (p+1) q c=0) :
    ∃ b,CechSimplicial.differential (inSubset X ∘ U) F p q b=c := by
  have hex : ∀ t : Fin (q+1) → κ,∃ b,
      SimplicialCochains.differential (CechSimplicial.intersection (inSubset X ∘ U) t : SSet) F p b=c t :=
    fun t ↦ intersection_primitive X U F t (hU t) p (c t) (congrFun hc t)
  choose b hb using hex
  exact ⟨b,funext hb⟩

end ANNS.Integral.SmallSingular
