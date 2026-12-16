module

public import ANNS.ChapterII.GoodDegreeOverlap

/-! # ANNS II.3.85. Evaluation on a genuine loop as an oriented edge sum -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval

variable {x y : X} (p : Path x y) (c : SingularCycles X G)
    (a : A (GX X G) U 1) (t : ℕ → I) (j : ℕ → ι)

theorem telescope (v : ι → X → G)
    (hv : ∀ i j x, x ∈ U i → x ∈ U j → v j x - v i x = entry a i j x)
    (hp : ∀ i {x y : X} (p : Path x y), Set.range p ⊆ U i →
      c.val (pathSimplex p) = v i x - v i y)
    (n : ℕ) (ht : ∀ k ≤ n, t k ≤ t (k+1))
    (hs : ∀ k ≤ n, Set.MapsTo p (Set.Icc (t k) (t (k+1))) (U (j k))) :
    c.val (pathSimplex (p.subpath (t 0) (t (n+1)))) =
      v (j 0) (p (t 0)) - v (j n) (p (t (n+1))) +
      ∑ k ∈ Finset.range n, entry a (j k) (j (k+1)) (p (t (k+1))) := by
  have step (k) (h : t k ≤ t (k+1))
      (e : Set.MapsTo p (Set.Icc (t k) (t (k+1))) (U (j k))) :
      c.val (pathSimplex (p.subpath (t k) (t (k+1)))) =
        v (j k) (p (t k)) - v (j k) (p (t (k+1))) := by
    apply hp
    rw [Path.range_subpath_of_le _ _ _ h]
    exact e.image_subset
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty,add_zero]
    exact step 0 (ht 0 le_rfl) (hs 0 le_rfl)
  | succ n ih =>
    have h₁ := ht n (Nat.le_succ _)
    have h₂ := ht (n+1) le_rfl
    have e := hv (j n) (j (n+1)) (p (t (n+1)))
      (hs n (Nat.le_succ _) ⟨h₁,le_rfl⟩) (hs (n+1) le_rfl ⟨le_rfl,h₂⟩)
    rw [sum_subpath c p _ (t (n+1)),ih (fun k h ↦ ht k (Nat.le_succ_of_le h))
      (fun k h ↦ hs k (Nat.le_succ_of_le h)),step (n+1) h₂ (hs _ le_rfl),
      Finset.sum_range_succ,← e]
    abel

theorem oriented_sum (hu : iSup U = ⊤) (h : Good U) (ha : d (GX X G) U 1 a = 0)
    (e : singularToCech hu h G 1 (singularClass c) = cl a ha)
    (γ : Path x x) (n : ℕ) (h₀ : t 0 = 0) (h₁ : t (n+1) = 1) (hj : j 0 = j n)
    (ht : ∀ k ≤ n, t k ≤ t (k+1))
    (hs : ∀ k ≤ n, Set.MapsTo γ (Set.Icc (t k) (t (k+1))) (U (j k))) :
    c.val (pathSimplex γ) =
      ∑ k ∈ Finset.range n, entry a (j k) (j (k+1)) (γ (t (k+1))) := by
  obtain ⟨v,hv,hp⟩ := potentials hu h a ha c e
  have E := telescope γ c a t j v hv hp n ht hs
  rw [h₀,h₁,Path.subpath_zero_one,
    show pathSimplex (γ.cast γ.source γ.target) = pathSimplex γ from rfl,γ.source,γ.target,hj,sub_self,zero_add] at E
  exact E

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
