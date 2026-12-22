module

public import ANNS.ChapterIII.BumpBall

/-! # ANNS III.2.156. Coordinate balls and a locally finite refinement lemma -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1340000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}

theorem Region.around (a : Coordinate A) (h : p ∈ a.e.source)
    {S : Set X} (s : S ∈ 𝓝 p) :
    ∃ b : Region A, b.a = a ∧ p ∈ b.dom ∧ b.outer ⊆ S := by
  obtain ⟨r,g,t⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (a.e.open_target.mem_nhds (a.e.map_source h)) (a.e.tendsto_symm h s))
  let b : Region A := ⟨a,a.e p,r,g,fun _ hz => (t hz).1⟩
  refine ⟨b,rfl,⟨h,mem_ball_self g⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (t hz).2

theorem Region.closure [T2Space X] (b : Region A) :
    IsCompact (_root_.closure (b.dom : Set X)) ∧ _root_.closure (b.dom : Set X) ⊆ b.a.e.source := by
  have l := closure_minimal b.subset b.compact.isClosed
  refine ⟨b.compact.of_isClosed_subset isClosed_closure l,l.trans ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact b.a.e.map_target (b.inside hz)

/-- Make a locally finite family with members in the given basis, even when
    the arbitrary refinement provided by paracompactness would lose this property. -/
theorem basis_cover [T2Space X] (K : CompactExhaustion X)
    {ι : Type} (B : ι → Opens X)
    (u : ∀ x : X, ∀ S ∈ 𝓝 x, ∃ i, x ∈ B i ∧ (B i : Set X) ⊆ S) :
    ∃ (J : Type) (_ : Countable J) (f : J → ι), iSup (B ∘ f) = ⊤ ∧
      LocallyFinite (fun j => (B (f j) : Set X)) := by
  let L := K.shiftr
  let D (n : ℕ) := L (n+1) \ interior (L n)
  have c (n : ℕ) : IsCompact (D n) := (L.isCompact (n+1)).diff isOpen_interior
  have g (n : ℕ) (x : D n) : (L.shiftr n)ᶜ ∈ 𝓝 x.val := by
    apply (L.shiftr.isCompact n).isClosed.isOpen_compl.mem_nhds
    cases n with
    | zero => exact notMem_empty _
    | succ n => exact fun t => x.property.2 (L.subset_interior_succ n t)
  choose i a d using fun n (x : D n) => u x.val _ (g n x)
  choose F t using fun n => (c n).elim_finite_subcover
    (fun x => (B (i n x) : Set X)) (fun x => (B (i n x)).isOpen)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,a n _⟩)
  refine ⟨Σ n, ↥(F n),inferInstance,fun j => i j.1 j.2.val,top_unique ?_,?_⟩
  · intro x _
    let n := Nat.find (K.exists_mem x)
    have h : x ∈ K n := Nat.find_spec (K.exists_mem x)
    have z : x ∉ L n := by
      have l : ∀ m < n, x ∉ K m := fun _ e => Nat.find_min (K.exists_mem x) e
      generalize n = k at l ⊢
      cases k with
      | zero => exact notMem_empty _
      | succ k => exact l k (Nat.lt_succ_self k)
    obtain ⟨y,f,b⟩ := mem_iUnion₂.mp (t n (show x ∈ D n from
      ⟨h,fun e => z (interior_subset e)⟩))
    exact Opens.mem_iSup.mpr ⟨⟨n,y,f⟩,b⟩
  · intro x
    obtain ⟨n,h⟩ := L.shiftr.exists_mem x
    refine ⟨interior (L.shiftr (n+1)),isOpen_interior.mem_nhds
      (L.shiftr.subset_interior_succ n h),?_⟩
    apply ((finite_Iio (n+1)).sigma
      (t := fun j => (univ : Set ↥(F j))) (fun _ _ => finite_univ)).subset
    rintro ⟨j,y⟩ ⟨z,q,r⟩
    refine ⟨?_,trivial⟩
    exact lt_of_not_ge fun e =>
      d j y.val q (L.shiftr.subset e (interior_subset r))

end ANNS.ChapterIII.Bumping.Support
