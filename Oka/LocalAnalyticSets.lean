module

public import Oka.SteinIdeal

/-! Finite unions and localization of analytic subsets described by sections of the structure sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {E F : Set X} {p : X} {U V W : Opens X} {I : Type}



/-- Local equations on one neighbourhood of a point. -/
def EquationsAt (A : Functions X) (E : Set X) (p : X) : Prop :=
  ∃ (U : Opens X), p ∈ U ∧ ∃ (I : Type) (_ : Fintype I) (g : I → Coeff A.R U),
    ∀ x : U, x.val ∈ E ↔ ∀ i, A.ev x (g i) = 0

theorem analytic_iff_equations : AnalyticSubset A E ↔ ∀ p, EquationsAt A E p := by
  constructor
  · intro h p
    obtain ⟨U,hp,n,g,hg⟩ := h p
    exact ⟨U,hp,Fin n,inferInstance,g,hg⟩
  intro h p
  obtain ⟨U,hp,I,fi,g,hg⟩ := h p
  let e := Fintype.equivFin I
  refine ⟨U,hp,_,g ∘ e.symm,fun x => (hg x).trans ?_⟩
  exact e.symm.surjective.forall (p := fun i => A.ev x (g i) = 0)

theorem EquationsAt.congr (h : EquationsAt A E p) (e : ∀ᶠ x in 𝓝 p, x ∈ E ↔ x ∈ F) :
    EquationsAt A F p := by
  obtain ⟨U,hp,I,fi,g,hg⟩ := h
  obtain ⟨S,he,ho,hm⟩ := mem_nhds_iff.mp e
  let V := U ⊓ (⟨S,ho⟩ : Opens X)
  let k : V ≤ U := inf_le_left
  refine ⟨V,⟨hp,hm⟩,I,fi,fun i => ρ A.R k (g i),?_⟩
  intro x
  simp only [A.res]
  exact (he x.property.2).symm.trans (hg ⟨x.val,x.property.1⟩)

theorem EquationsAt.empty (A : Functions X) (p : X) : EquationsAt A ∅ p := by
  refine ⟨⊤,trivial,Unit,inferInstance,fun _ => 1,?_⟩
  simp

theorem EquationsAt.union (h : EquationsAt A E p) (k : EquationsAt A F p) :
    EquationsAt A (E ∪ F) p := by
  obtain ⟨U,hp,I,fi,g,hg⟩ := h
  obtain ⟨V,hq,J,fj,u,hu⟩ := k
  let a : U ⊓ V ≤ U := inf_le_left
  let b : U ⊓ V ≤ V := inf_le_right
  refine ⟨U ⊓ V,⟨hp,hq⟩,I × J,inferInstance,
    fun t => ρ A.R a (g t.1) * ρ A.R b (u t.2),?_⟩
  intro x
  have he := hg ⟨x.val,a x.property⟩
  have hf := hu ⟨x.val,b x.property⟩
  simp only [map_mul,A.res,mul_eq_zero,mem_union,Prod.forall]
  constructor
  · rintro (hx|hx) i j
    · exact Or.inl (he.mp hx i)
    · exact Or.inr (hf.mp hx j)
  · intro hh
    by_cases hx : x.val ∈ E
    · exact Or.inl hx
    obtain ⟨i,hi⟩ := not_forall.mp (mt he.mpr hx)
    exact Or.inr (hf.mpr fun j => (hh i j).resolve_left hi)

theorem EquationsAt.finite_union [Fintype I] {G : I → Set X}
    (h : ∀ i, EquationsAt A (G i) p) : EquationsAt A (⋃ i, G i) p := by
  suffices e : ∀ s : Finset I, EquationsAt A (⋃ i ∈ s, G i) p by simpa using e Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using empty A p
  | @insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i).union ih

end Oka.Grauert
