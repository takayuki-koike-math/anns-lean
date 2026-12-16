module

public import Oka.SteinSeries

/-! Proper holomorphic mapping to a single finite-dimensional space.
Alternate two groups of coordinates so that the next shell cannot cancel the current one. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {d : ℕ} {K B : Set X}


namespace ShellTower
variable (E : ShellTower A)

def color (n : ℕ) : Fin 2 := ⟨n % 2, by omega⟩

theorem different (n : ℕ) : color n ≠ color (n+1) := by
  intro he
  have h := congrArg Fin.val he
  change n % 2 = (n+1) % 2 at h
  omega

variable [Fintype J]
abbrev Rows (A : Functions X) (J : Type) := Fin 2 × J → A.Global

theorem block (H : IsStein A) (D : LocalDimensionLE A d) (hj : 2*d < Fintype.card J)
    (n : ℕ) (g : Rows A J) {ε : ℝ} (he : 0 < ε) :
    ∃ a : Rows A J, (∀ i, (E.P n).Tiny (a i) ε) ∧
      (∀ i, i.1 ≠ color n → a i = 0) ∧
      ∀ x ∈ E.shell n, ∃ j, (n : ℝ) + 2 ≤ ‖A.val ((g+a) (color n,j)) x‖ := by
  obtain ⟨B,hB⟩ := (E.shell_compact n).bddAbove_image (A.tuple_cont g).norm.continuousOn
  obtain ⟨a,ha,ha'⟩ := (E.P n).compressed H D (E.shell_compact n) (E.protects n)
    (n+2+B) he hj
  let b : Rows A J := fun i => if i.1 = color n then a i.2 else 0
  refine ⟨b,fun i => ?_,fun i hi => ite_eq_right hi,?_⟩
  · unfold b
    split
    · exact ha _
    · exact (E.P n).tiny_zero he.le
  intro x hx
  obtain ⟨j,hj⟩ := ha' x hx
  refine ⟨j,?_⟩
  have hb : ‖A.val (g (color n,j)) x‖ ≤ B :=
    (norm_le_pi_norm (A.tuple g x) (color n,j)).trans (hB ⟨x,hx,rfl⟩)
  have hl := norm_sub_norm_le (A.val (a j) x) (-A.val (g (color n,j)) x)
  rw [norm_neg,sub_neg_eq_add,add_comm] at hl
  rw [Pi.add_apply,show b (color n,j) = a j from ite_eq_left rfl]
  have e : A.val (g (color n,j) + a j) x =
      A.val (g (color n,j)) x + A.val (a j) x := map_add _ _ _
  rw [e]
  linarith

theorem escape (H : IsStein A) (D : LocalDimensionLE A d) (hj : 2*d < Fintype.card J) :
    ∃ f : Rows A J, ∀ n, ∀ x ∈ E.shell n, (n : ℝ) ≤ ‖A.tuple f x‖ := by
  obtain ⟨ε,he,he',hs⟩ := E.toTower.weights H
  choose b hb hz hl using fun (n : ℕ) (g : Rows A J) => E.block H D hj n g (he n)
  let p : ℕ → Rows A J := Nat.rec 0 (fun n g => g + b n g)
  let a (n : ℕ) := b n (p n)
  have hp (n : ℕ) : p n = ∑ k ∈ Finset.range n, a k := by
    induction n with
    | zero => rw [Finset.sum_range_zero]; rfl
    | succ n ih => rw [Finset.sum_range_succ,← ih]
  choose f hf using fun i => hs (fun n => a n i) (fun n => hb n _ i)
  refine ⟨f,fun n x hx => ?_⟩
  obtain ⟨j,hj'⟩ := hl n (p n) x hx
  let i := (color n,j)
  have hsum : HasSum (fun k => A.val (a (k+(n+2)) i) x)
      (A.val (f i) x - ∑ k ∈ Finset.range (n+2), A.val (a k i) x) :=
    (hasSum_nat_add_iff' _).mpr (hf i x)
  have hm := hsum.norm_le_of_bounded
    (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) (by
      intro k
      have hsub : x ∈ (E.P (k+(n+2))).inner :=
        E.inside _ (E.monoC (Nat.le_add_left _ _) hx.1)
      apply ((hb _ (p (k+(n+2))) i).norm x hsub).trans
      exact (he' _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)))
  have hp' : ∑ k ∈ Finset.range (n+2), A.val (a k i) x = A.val (p (n+1) i) x := by
    rw [Finset.sum_range_succ]
    have h0 : a (n+1) i = 0 := hz (n+1) _ _ (different n)
    rw [h0]
    have hpp := congrArg (fun g : Rows A J => A.val (g i) x) (hp (n+1))
    apply Eq.trans _ hpp.symm
    simp only [Functions.val,Finset.sum_apply,map_sum,map_zero,add_zero]
  rw [hp',norm_sub_rev,show (1-1/2:ℝ)⁻¹ = 2 by norm_num] at hm
  change (n : ℝ)+2 ≤ ‖A.val (p (n+1) i) x‖ at hj'
  apply le_trans _ (norm_le_pi_norm (A.tuple f x) i)
  change (n : ℝ) ≤ ‖A.val (f i) x‖
  linarith [norm_sub_norm_le (A.val (p (n+1) i) x) (A.val (f i) x)]

end ShellTower


/-- A finite-dimensional proper holomorphic map. Injectivity and the local embedding
condition will be obtained by adjoining further functions. -/
theorem IsStein.proper_map [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    (H : IsStein A) (D : LocalDimensionLE A d) :
    ∃ f : Fin 2 × Fin (2*d+1) → A.Global, IsProperMap (A.tuple f) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    exact ⟨0,isProperMap_iff_isCompact_preimage.mpr
      ⟨A.tuple_cont _,fun _ _ => (Set.toFinite _).isCompact⟩⟩
  | inr h =>
    obtain ⟨E⟩ := H.shellTower
    obtain ⟨f,hf⟩ := E.escape H D (J := Fin (2*d+1)) (by simp)
    refine ⟨f,isProperMap_iff_isCompact_preimage.mpr ⟨A.tuple_cont _,fun K hk => ?_⟩⟩
    obtain ⟨r,hr⟩ := hk.bddAbove_image continuous_norm.continuousOn
    obtain ⟨n,hn⟩ := exists_nat_gt r
    refine (E.compact (n+1)).of_isClosed_subset (hk.isClosed.preimage (A.tuple_cont f)) ?_
    intro x hx
    by_contra he
    obtain ⟨m,hmt,hm⟩ := E.exists_shell n x he
    exact (not_le.mpr hn) ((Nat.cast_le.mpr hmt).trans
      ((hf m x hm).trans (hr ⟨_,hx,rfl⟩)))

end Oka.Stein
