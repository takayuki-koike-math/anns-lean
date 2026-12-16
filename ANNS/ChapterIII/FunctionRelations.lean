module

public import ANNS.ChapterIII.ProductRelations
public import ANNS.ChapterIII.UnitStalk

/-! # ANNS III.1.37 and III.1.41. A formulation using holomorphic functions alone -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Holomorphic
open Filter Set
open scoped Topology
open Oka.AnalyticSheaf
open Coherence
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Opens E} {U W : Opens Ω} {p : Ω}

open Oka (HolGerm germAt)
open Oka.Transfer (ρ)
variable {I : Type} [Fintype I] [FiniteDimensional ℂ E]

/-- Common generators of the relations between analytic functions, with no
categorical data in the conclusion. -/
def RelationFamily {D : Opens E} (f : I → E → ℂ) (hf : ∀ i, AnalyticOnNhd ℂ (f i) D)
    (p : D) : Prop :=
  ∃ (V : Opens E) (j : V ≤ D) (_ : p.val ∈ V) (L : Type) (_ : Fintype L)
    (G : L → I → E → ℂ) (hG : ∀ l i, AnalyticOnNhd ℂ (G l i) V),
      (∀ l, ∀ z ∈ V, ∑ i, G l i z * f i z = 0) ∧
      ∀ (z : E) (h : z ∈ V) (a : I → HolGerm E),
        ∑ i, a i * germAt (f i) z (hf i z (j h)) = 0 →
          ∃ b : L → HolGerm E, ∀ i, ∑ l, b l * germAt (G l i) z (hG l i z h) = a i

theorem relation_family (h : CoherentRing (sheaf Ω)) (f : I → E → ℂ)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) Ω) (p : Ω) : RelationFamily (D := Ω) f hf p := by
  let s := fun i ↦ global Ω (f i) (hf i)
  obtain ⟨V,j,hp,L,fl,G,hG,gen⟩ := scalar_generators h s p trivial
  let F := fun l i ↦ functionOfSection Ω V (E := E) (G l i)
  have sub : ambientOpen Ω V ≤ Ω := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  refine ⟨ambientOpen Ω V,sub,(ambientPoint hp).property,L,fl,F,
    fun l i ↦ functionOfSection_analytic Ω V (G l i),?_,?_⟩
  · rintro l _ ⟨x,hx,rfl⟩
    let e := sectionValue (D := Ω) (U := V) (E := E) ⟨x,hx⟩
    have he := congrArg e (hG l)
    rw [map_sum,map_zero] at he
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) he
    rw [map_mul]
    exact congrArg (fun u ↦ u * f i x.val) (functionOfSection_value Ω V (G l i) ⟨x,hx⟩)
  · rintro _ ⟨x,hx,rfl⟩ a ha
    let e := stalkEquiv x
    have eq : ∑ i, e.symm (a i) * germR (sheaf Ω) (j hx) (s i) = 0 := by
      apply e.injective
      rw [map_sum,map_zero]
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) ha
      rw [map_mul,RingEquiv.apply_symm_apply]
      exact congrArg (fun u ↦ a i * u) (global_germ x (f i) (hf i))
    obtain ⟨b,hb⟩ := gen x hx _ eq
    refine ⟨fun l ↦ e (b l),fun i ↦ ?_⟩
    have he := congrArg e (hb i)
    rw [map_sum,RingEquiv.apply_symm_apply] at he
    refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_) he
    rw [map_mul]
    exact congrArg (fun u ↦ e (b l) * u) ((stalkEquiv_germ hx (G l i)).trans
      (sectionAt_apply hx (G l i))).symm

end ANNS.ChapterIII.Holomorphic

namespace ANNS.ChapterIII
open Holomorphic

/-- Apply Oka I to ordinary holomorphic functions on an open subset of ℂⁿ. -/
theorem theorem_1_41_functions {n : ℕ} (Ω : Opens (Fin n → ℂ))
    {I : Type} [Fintype I] (f : I → (Fin n → ℂ) → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (f i) Ω) (p : Ω) :
    RelationFamily (D := Ω) f
      (fun i ↦ Oka.Cauchy.analyticOnNhd_of_differentiableOn Ω.isOpen (hf i)) p :=
  relation_family (theorem_1_41 n Ω) f _ p

end ANNS.ChapterIII
