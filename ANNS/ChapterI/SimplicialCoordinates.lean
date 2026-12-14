module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Tactic

/-! # Barycentric coordinate realizations for ANNS I.7.20

The ambient function space may have infinitely many coordinates. Each point
belongs to a finite face. The product topology makes all barycentric coordinate
functions continuous; local finiteness of the closed faces is recorded explicitly
when it is needed for the locally finite good cover.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped Classical

namespace ANNS.SimplicialStars

variable {ι : Type*}

def closedFace (s : Finset ι) : Set (ι → ℝ) :=
  {x | (∀ i,0 ≤ x i) ∧ (∀ i,i ∉ s → x i=0) ∧ ∑ i ∈ s,x i=1}

def realization (K : PreAbstractSimplicialComplex ι) : Set (ι → ℝ) :=
  {x | ∃ s ∈ K.faces,x ∈ closedFace s}

def ambientStar (K : PreAbstractSimplicialComplex ι) (s : Finset ι) : Set (ι → ℝ) :=
  {x | x ∈ realization K ∧ ∀ i ∈ s,0 < x i}

def star (K : PreAbstractSimplicialComplex ι) (s : Finset ι) : Set (realization K) :=
  {x | ∀ i ∈ s,0 < x.val i}

def barycenter (s : Finset ι) : ι → ℝ := fun i ↦ if i ∈ s then (s.card : ℝ)⁻¹ else 0

theorem barycenter_mem (s : Finset ι) (hs : s.Nonempty) : barycenter s ∈ closedFace s := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  refine ⟨fun i ↦ ?_,fun i hi ↦ by simp [barycenter,hi],?_⟩
  · unfold barycenter
    split_ifs <;> positivity
  · simp [barycenter,hc.ne']

theorem barycenter_pos {s : Finset ι} (hs : s.Nonempty) {i : ι} (hi : i ∈ s) :
    0 < barycenter s i := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  simp [barycenter,hi,hc]

theorem convex_closedFace (s : Finset ι) : Convex ℝ (closedFace s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_,?_⟩
  · intro i hi
    change a*x i+b*y i=0
    rw [hx.2.1 i hi,hy.2.1 i hi]
    ring
  · simp_rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,hx.2.2,hy.2.2,mul_one,hab]

theorem closedFace_mono {s t : Finset ι} (hst : s ⊆ t) : closedFace s ⊆ closedFace t := by
  intro x hx
  refine ⟨hx.1,fun i hi ↦ hx.2.1 i (fun his ↦ hi (hst his)),?_⟩
  rw [← hx.2.2]
  exact (Finset.sum_subset hst (fun i _ hi ↦ hx.2.1 i hi)).symm

theorem star_vertices_in_face {K : PreAbstractSimplicialComplex ι} {s t : Finset ι}
    {x : ι → ℝ} (hx : x ∈ ambientStar K s) (hxt : x ∈ closedFace t) : s ⊆ t := by
  intro i hi
  by_contra hit
  exact (ne_of_gt (hx.2 i hi)) (hxt.2.1 i hit)

/-- The Appendix's straight-line contraction remains in the same containing face. -/
theorem starConvex_ambientStar (K : PreAbstractSimplicialComplex ι) {s : Finset ι}
    (hs : s ∈ K.faces) : StarConvex ℝ (barycenter s) (ambientStar K s) := by
  have hne : s.Nonempty := (K.isRelLowerSet_faces hs).1
  intro x hx a b ha hb hab
  obtain ⟨t,ht,hxt⟩ := hx.1
  have hst := star_vertices_in_face hx hxt
  have hbt := closedFace_mono hst (barycenter_mem s hne)
  refine ⟨⟨t,ht,convex_closedFace t hbt hxt ha hb hab⟩,?_⟩
  intro i hi
  change 0 < a*barycenter s i+b*x i
  by_cases hz : a=0
  · have hb1 : b=1 := by linarith
    simpa only [hz,hb1,zero_mul,one_mul,zero_add] using hx.2 i hi
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (lt_of_le_of_ne ha (Ne.symm hz)) (barycenter_pos hne hi))
      (mul_nonneg hb (le_of_lt (hx.2 i hi)))

def starHomeomorph (K : PreAbstractSimplicialComplex ι) (s : Finset ι) :
    star K s ≃ₜ ambientStar K s where
  toFun x := ⟨x.val.val,x.val.property,x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem star_contractible (K : PreAbstractSimplicialComplex ι) {s : Finset ι}
    (hs : s ∈ K.faces) : ContractibleSpace (star K s) := by
  have hne : s.Nonempty := (K.isRelLowerSet_faces hs).1
  have : ContractibleSpace (ambientStar K s) :=
    (starConvex_ambientStar K hs).contractibleSpace
      ⟨barycenter s,⟨s,hs,barycenter_mem s hne⟩,fun _ hi ↦ barycenter_pos hne hi⟩
  exact (starHomeomorph K s).contractibleSpace

end ANNS.SimplicialStars
