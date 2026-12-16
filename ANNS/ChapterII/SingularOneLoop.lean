module

public import ANNS.ChapterII.SingularOnePaths
public import ANNS.ChapterII.GoodDegreePairing
public import ANNS.ChapterII.SingularEdgeSheaf

/-! # ANNS II.3.81, II.3.85. All covers and arbitrary subdivisions, including the closing face. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval

variable {o : X} (γ : Path o o)
    (a : A (GX X G) U 1) (ha : d (GX X G) U 1 a = 0) (hu : iSup U = ⊤)
    (n : ℕ) (t : ℕ → I) (j : ℕ → ι)
    (h₀ : t 0 = 0) (h₁ : t (n+1) = 1)
    (ht : ∀ k ≤ n, t k ≤ t (k+1))
    (hs : ∀ k ≤ n, Set.MapsTo γ (Set.Icc (t k) (t (k+1))) (U (j k)))

include h₀ h₁ ht hs in
theorem loop_sum :
    loopValue γ G (SingularEdge.toSingular hu G 1 (cl a ha)) =
      (∑ k ∈ Finset.range n, entry a (j k) (j (k+1)) (γ (t (k+1)))) +
        entry a (j n) (j 0) o := by
  obtain ⟨c,hc⟩ := representative (SingularEdge.toSingular hu G 1 (cl a ha))
  obtain ⟨v,hv,hp⟩ := path_potentials hu a ha c hc.symm
  have e := telescope γ c a t j v hv hp n ht hs
  have hi : o ∈ U (j 0) := by
    have h := hs 0 (Nat.zero_le n) ⟨le_rfl,ht _ (Nat.zero_le n)⟩
    rwa [h₀,γ.source] at h
  have hl : o ∈ U (j n) := by
    have h := hs n le_rfl ⟨ht _ le_rfl,le_rfl⟩
    rwa [h₁,γ.target] at h
  rw [h₀,h₁,Path.subpath_zero_one,
    show pathSimplex (γ.cast γ.source γ.target) = pathSimplex γ from rfl,γ.source,γ.target,
    hv _ _ o hl hi] at e
  rw [← hc,loopValue_class,e,add_comm]

include h₀ h₁ ht hs in
theorem loop_sum_global :
    loopValue γ G (SingularEdge.comparison X G 1 (leg (GX X G).obj 1 hu (cl a ha))) =
      (∑ k ∈ Finset.range n, entry a (j k) (j (k+1)) (γ (t (k+1)))) +
        entry a (j n) (j 0) o := by
  rw [SingularEdge.comparison_leg]
  exact loop_sum γ a ha hu n t j h₀ h₁ ht hs

include h₀ h₁ ht hs in
theorem loop_sum_sheaf [T2Space X] [ParacompactSpace X] :
    loopValue γ G (SingularEdge.sheafMap X G 1 (kappa (GX X G) 1 hu (cl a ha))) =
      (∑ k ∈ Finset.range n, entry a (j k) (j (k+1)) (γ (t (k+1)))) +
        entry a (j n) (j 0) o := by
  rw [SingularEdge.sheafMap_kappa]
  exact loop_sum γ a ha hu n t j h₀ h₁ ht hs

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
