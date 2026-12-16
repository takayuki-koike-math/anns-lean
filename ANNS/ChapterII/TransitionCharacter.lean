module

public import ANNS.ChapterII.TransitionClass
public import ANNS.ChapterII.CechFirstGlobal

/-! # II.3.85. The sign of the oriented Čech character and the sheaf classification -/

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

/-- Multiply the actual Čech sections along the oriented edges,
evaluated at the common endpoints of the consecutive segments. -/
def oriented (j : ℕ → ι) (z : ℕ → X) (n : ℕ) : G :=
  ∏ k ∈ Finset.range n, (value (edges c h) (j k) (j (k+1)) (z (k+1))).toMul

theorem oriented_eq_inv (j : ℕ → ι) (z : ℕ → X) (n : ℕ)
    (hj : ∀ k < n, z (k+1) ∈ c.U (j k) ∩ c.U (j (k+1))) :
    oriented c h j z n = (c.transportProduct j z n)⁻¹ := by
  induction n with
  | zero => simp [oriented,Cocycle.transportProduct]
  | succ n ih =>
    obtain ⟨hu,hv⟩ := hj n (Nat.lt_succ_self _)
    unfold oriented at *
    rw [Finset.prod_range_succ,ih (fun k hk ↦ hj k (Nat.lt_succ_of_lt hk)),edge_value _ _ _ _ _ hu hv,
      Cocycle.transportProduct,mul_inv_rev,c.transition_inverse _ _ hu hv,inv_inv]
    rfl

/-- For every subdivision the oriented edge product recovers the inverse of
the endpoint character of I.7.31. In particular the product is independent of
the subdivision and of the intermediate chart choices. -/
theorem remark_3_85_inverse {F : Type} [MulAction G F] [FaithfulSMul G F]
    {x : X} (i : ι) (hi : x ∈ c.U i) (γ : Path x x)
    (n : ℕ) (t : ℕ → unitInterval) (j : ℕ → ι)
    (h₀ : t 0 = 0) (h₁ : t (n+1) = 1) (hj : j 0 = i) (hj' : j n = i)
    (ht : ∀ k ≤ n, t k ≤ t (k+1))
    (hs : ∀ k ≤ n, Set.MapsTo γ (Set.Icc (t k) (t (k+1))) (c.U (j k))) :
    oriented c h j (fun k ↦ γ (t k)) n =
      (c.flatMonodromy (F := F) h i hi (Flat.classOf γ))⁻¹ := by
  rw [loop_product c h F i hi γ n t j h₀ h₁ hj hj' ht hs]
  apply oriented_eq_inv
  intro k hk
  exact ⟨hs k hk.le ⟨ht k hk.le,le_rfl⟩,hs (k+1) hk ⟨le_rfl,ht _ hk⟩⟩

def degreeOne (X : TopCat.{0}) (G : Type) [CommGroup G] :
    Global (sheaf X G) 1 ≃+ Hs (sheaf X G) 1 := by
  have := global_degree_one_iso (sheaf X G)
  exact AddEquiv.ofBijective (globalMap (sheaf X G) 1).hom
    ⟨(AddCommGrpCat.mono_iff_injective _).mp inferInstance,
      (AddCommGrpCat.epi_iff_surjective _).mp inferInstance⟩

def sheafEquiv (X : TopCat.{0}) [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (G F : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [FaithfulSMul G F] :
    Classes X G F ≃ Hs (sheaf X G) 1 :=
  (remark_3_85 X G F).trans (degreeOne X G).toEquiv

theorem sheafEquiv_apply [IsTopologicalGroup G] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] {F : Type} [TopologicalSpace F] [MulAction G F]
    [ContinuousSMul G F] [FaithfulSMul G F] (P : Presented X G F) :
    sheafEquiv X G F (Quotient.mk (iso X G F) P) =
      kappa (sheaf X G) 1 (full P.space.atlas.cocycle)
        (cl (edges _ P.flat) (closed _ P.flat)) := global_apply _ _ _ _

end FlatClass
end ANNS.ChapterII.Transition
