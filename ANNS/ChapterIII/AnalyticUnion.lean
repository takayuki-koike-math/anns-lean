module

public import ANNS.ChapterIII.EmptyGerm

/-! # ANNS III.2.39. Unions of analytic sets and germs are cut out by pairwise products -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Branches

variable {P Q Z : SetGerm R x} {I J : Ideal (LocalRing R x)}

def product (s : Fin m → Sections R.space U) (t : Fin k → Sections R.space V) :
    Fin (m*k) → Sections R.space (U ⊓ V) := fun a ↦
  shrinkTuple (U := U) inf_le_left s (finProdFinEquiv.symm a).1 *
    shrinkTuple (U := V) inf_le_right t (finProdFinEquiv.symm a).2

theorem product_eq (s : Fin m → Sections R.space U) (t : Fin k → Sections R.space V)
    (y : ↥(U ⊓ V)) :
    (∀ a, R.value y (product s t a) = 0) ↔
    (∀ i, R.value (U := U) ⟨y.val,y.property.1⟩ (s i) = 0) ∨
    (∀ j, R.value (U := V) ⟨y.val,y.property.2⟩ (t j) = 0) := by
  simp only [product,shrinkTuple,map_mul,value_res,mul_eq_zero]
  constructor
  · intro h
    by_cases hs : ∀ i, R.value (U := U) ⟨y.val,y.property.1⟩ (s i) = 0
    · exact Or.inl hs
    obtain ⟨i,hi⟩ := not_forall.mp hs
    refine Or.inr fun j ↦ Or.resolve_left ?_ hi
    simpa only [Equiv.symm_apply_apply] using h (finProdFinEquiv (i,j))
  rintro (h|h) a
  · exact Or.inl (h _)
  exact Or.inr (h _)

theorem analytic_union (hA : AnalyticSubset R A) (hB : AnalyticSubset R B) :
    AnalyticSubset R (A ∪ B) := by
  intro x
  obtain ⟨U,hu,m,s,hs⟩ := hA x
  obtain ⟨V,hv,k,t,ht⟩ := hB x
  exact ⟨U ⊓ V,⟨hu,hv⟩,m*k,product s t,fun y ↦
    (or_congr (hs ⟨y.val,y.property.1⟩) (ht ⟨y.val,y.property.2⟩)).trans (product_eq s t y).symm⟩

theorem set_union (x : R.space) (A B : Set R.space) :
    setGerm R x (A ∪ B) = setGerm R x A ⊔ setGerm R x B := rfl

theorem Analytic.sup (hP : Analytic R x P) (hQ : Analytic R x Q) : Analytic R x (P ⊔ Q) := by
  obtain ⟨U,hu,m,s,rfl⟩ := hP
  obtain ⟨V,hv,k,t,rfl⟩ := hQ
  refine ⟨U ⊓ V,⟨hu,hv⟩,m*k,product s t,?_⟩
  rw [← set_union,setGerm_eq]
  filter_upwards [U.isOpen.mem_nhds hu,V.isOpen.mem_nhds hv] with y hy hz
  have e : y ∈ U ⊓ V := ⟨hy,hz⟩
  rw [Set.mem_union,zeros_iff _ e,zeros_iff _ hy,zeros_iff _ hz]
  exact product_eq s t ⟨y,e⟩

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
