module

public import ANNS.ChapterII.GoodDegreePairing
public import ANNS.ChapterII.TransitionCharacter

/-! # II.3.85. Ordinary singular evaluation is the inverse endpoint character -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
variable {X : TopCat.{0}}

namespace FlatClass
variable {ι : Type} {G : Type} [CommGroup G] [TopologicalSpace G]
    (c : Cocycle ι X G) (h : c.IsFlat)


open ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
variable {κ : Type} {U : κ → Opens X} (hu : iSup U = ⊤) (hg : Good U)

theorem edge_products (j : ℕ → ι) (z : ℕ → X) (n : ℕ)
    (hj : ∀ k < n, z (k+1) ∈ c.U (j k) ∩ c.U (j (k+1))) :
    (∑ k ∈ Finset.range n, entry (edges c h) (j k) (j (k+1)) (z (k+1))).toMul =
      oriented c h j z n := by
  induction n with
  | zero => simp [oriented]
  | succ n ih =>
    have hn := hj n (Nat.lt_succ_self _)
    have hx : z (n+1) ∈ meet (family c) ![j n,j (n+1)] := by
      intro k
      fin_cases k
      · exact hn.1
      · exact hn.2
    have E : entry (edges c h) (j n) (j (n+1)) (z (n+1)) =
        value (edges c h) (j n) (j (n+1)) (z (n+1)) :=
      (entry_eq _ ![j n,j (n+1)] ⟨_,hx⟩).trans (value_eq _ ![j n,j (n+1)] ⟨_,hx⟩).symm
    unfold oriented at *
    rw [Finset.sum_range_succ,Finset.prod_range_succ,
      show ∀ a b : Additive G, (a + b).toMul = a.toMul * b.toMul from fun _ _ ↦ rfl,
      ih (fun k hk ↦ hj k (Nat.lt_succ_of_lt hk)),E]

/-- The sheaf class is formed directly on the atlas, which need not be a
good cover or subordinate to the one used for the comparison. -/
def singularTransition :
    ANNS.AlgebraicTopology.SingularCohomology X (Additive G) 1 :=
  proposition_3_81_one hu hg (Additive G)
    (kappa (sheaf X G) 1 (full c) (cl (edges c h) (FlatClass.closed c h)))

/-- ANNS II.3.85, pp. 291–292. This evaluates a singular class on the single
one-simplex of the original loop. The subdivision is chosen inside the proof. -/
theorem remark_3_85_monodromy {F : Type} [MulAction G F] [FaithfulSMul G F]
    {x : X} (i : ι) (hi : x ∈ c.U i) (γ : Path x x) :
    (loopValue γ (Additive G) (singularTransition c h hu hg)).toMul =
      (c.flatMonodromy (F := F) h i hi (Flat.classOf γ))⁻¹ := by
  obtain ⟨a,ha⟩ := representative (singularTransition c h hu hg)
  have e : singularToSheaf hu hg (Additive G) 1 (singularClass a) =
      kappa (sheaf X G) 1 (full c) (cl (edges c h) (FlatClass.closed c h)) := by
    rw [ha]
    exact (proposition_3_81_one hu hg (Additive G)).symm_apply_apply _
  obtain ⟨n,t,j,h₀,h₁,hj,hj',ht,hs,he⟩ :=
    loop_formula hu hg (full c) (edges c h) (FlatClass.closed c h) a e i hi γ
  rw [← ha,loopValue_class,he]
  exact (edge_products c h j (fun k ↦ γ (t k)) n (by
    intro k hk
    exact ⟨hs k hk.le ⟨ht k hk.le,le_rfl⟩,hs (k+1) hk ⟨le_rfl,ht _ hk⟩⟩)).trans
      (remark_3_85_inverse c h (F := F) i hi γ n t j h₀ h₁ hj hj' ht hs)

end FlatClass
end ANNS.ChapterII.Transition
