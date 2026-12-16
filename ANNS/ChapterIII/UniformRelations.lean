module

public import ANNS.ChapterIII.CoherentDefinition

/-! # ANNS III.1.36–37. Uniform generators for all germ relations on a neighbourhood -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Coherence
open ChapterII.SheafModules
open Oka.SiteSections

variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {M : SheafOfModules.{0} R} {U V W : Opens X} {x : X} {I : Type}

open Oka.Transfer (rst ρ rst_smul rst_sum rst_rst rst_zero rr Equation Solved)

theorem finite_germ_equalities [Finite I] (h : x ∈ U) (a b : I → Coeff R U)
    (e : ∀ i, germR R h (a i) = germR R h (b i)) :
    ∃ (T : Opens X) (k : T ≤ U), x ∈ T ∧ ∀ i, ρ R k (a i) = ρ R k (b i) := by
  choose D hd j _ hj using fun i ↦ equal_coeff h h _ _ (e i)
  let T : Opens X := ⟨(U : Set X) ∩ ⋂ i, (D i : Set X),
    U.isOpen.inter (isOpen_iInter_of_finite fun i ↦ (D i).isOpen)⟩
  have l (i : I) : T ≤ D i := fun _ ht ↦ Set.mem_iInter.mp ht.2 i
  refine ⟨T,fun _ ht ↦ ht.1,⟨h,Set.mem_iInter.mpr hd⟩,fun i ↦ ?_⟩
  simpa only [rr] using congrArg (ρ R (l i)) (hj i)

variable [Fintype I]

/-- An actual tuple of section representatives satisfying the relation on
a common neighbourhood, starting only with a relation at one point. -/
theorem represent_relation (s : I → Sec M U) (i : V ≤ U) (h : x ∈ V)
    (a : I → ringAt R x) (ha : ∑ u, a u • germ M (i h) (s u) = 0) :
    ∃ (W : Opens X) (j : W ≤ V) (k : x ∈ W) (b : I → Coeff R W),
      Equation M s (j.trans i) b ∧ ∀ u, germR R k (b u) = a u := by
  obtain ⟨T,j,ht,b,hb⟩ := coefficient_representatives h a
  have he : germ M ht (∑ u, b u • rst M (j.trans i) (s u)) = germ M ht 0 := by
    rw [germ_sum, map_zero]
    simpa only [hb] using ha
  obtain ⟨W,hw,l,_,e⟩ := agree_near ht ht _ _ he
  refine ⟨W,l.trans j,hw,fun u ↦ ρ R l (b u),?_,fun u ↦ ?_⟩
  · simpa only [Equation,rst_sum,rst_smul,rst_rst,rst_zero] using e
  · exact (germR_res l hw (b u)).trans (hb u)

/-- The coefficients belong to the ambient stalk on X, even if U is proper.
One finite family is required to generate at *every* point of V. -/
def UniformRelations (M : SheafOfModules.{0} R) (s : I → Sec M U) : Prop :=
  ∀ p ∈ U, ∃ (V : Opens X) (i : V ≤ U) (_ : p ∈ V) (L : Type) (_ : Fintype L)
      (G : L → I → Coeff R V), (∀ l, Equation M s i (G l)) ∧
    ∀ (x : X) (h : x ∈ V) (a : I → ringAt R x),
      ∑ u, a u • germ M (i h) (s u) = 0 →
        ∃ b : L → ringAt R x, ∀ u, (∑ l, b l * germR R h (G l u)) = a u

theorem uniform_of_solved (s : I → Sec M U)
    (hs : ∀ p ∈ U, Solved R U p I (fun i ↦ Equation M s i)) :
    UniformRelations M s := by
  intro p hp
  obtain ⟨V,i,hV,L,fl,G,hG,gen⟩ := hs p hp
  refine ⟨V,i,hV,L,fl,G,hG,fun x h a ha ↦ ?_⟩
  obtain ⟨W,j,hw,c,hc,ec⟩ := represent_relation s i h a ha
  obtain ⟨T,k,ht,b,hb⟩ := gen W j c hc x hw
  refine ⟨fun l ↦ germR R ht (b l),fun u ↦ ?_⟩
  have e := congrArg (germR R ht) (hb u)
  simp only [map_sum,map_mul,germR_res] at e
  exact e.trans (ec u)

theorem solved_of_uniform (s : I → Sec M U)
    (hs : UniformRelations M s) (p : X) (hp : p ∈ U) :
    Solved R U p I (fun i ↦ Equation M s i) := by
  obtain ⟨V,i,hV,L,fl,G,hG,gen⟩ := hs p hp
  refine ⟨V,i,hV,L,fl,G,hG,fun W j a ha x hx ↦ ?_⟩
  have he := congrArg (germ M hx) ha
  rw [germ_sum,map_zero] at he
  obtain ⟨b,hb⟩ := gen x (j hx) (fun u ↦ germR R hx (a u)) he
  obtain ⟨T,k,ht,c,hc⟩ := coefficient_representatives hx b
  let z : I → Coeff R T := fun u ↦ ∑ l, c l * ρ R (k.trans j) (G l u)
  have e (u : I) : germR R ht (z u) = germR R ht (ρ R k (a u)) := by
    simp only [z,map_sum,map_mul,hc,germR_res]
    exact hb u
  obtain ⟨D,d,hd,ed⟩ := finite_germ_equalities ht _ _ e
  refine ⟨D,d.trans k,hd,fun l ↦ ρ R d (c l),fun u ↦ ?_⟩
  simpa only [z,map_sum,map_mul,rr] using ed u

theorem relations_iff_uniform (s : I → Sec M U) :
    LocallyFinitelyGenerated (Relations M s) ↔ UniformRelations M s := by
  classical
  rw [relations_iff]
  constructor
  · intro h
    apply uniform_of_solved
    have e := Oka.Transfer.solved_of_kernel M U (columns M s) h
    rwa [cols_columns] at e
  · intro h
    apply Oka.Transfer.kernel_of_solved
    rw [cols_columns]
    exact solved_of_uniform s h

theorem Coherent.uniform (h : Coherent M) (s : I → Sec M U) : UniformRelations M s :=
  uniform_of_solved s (Oka.Transfer.solved M U ((coherent_iff_oka _).mp h) s)

end ANNS.ChapterIII.Coherence
