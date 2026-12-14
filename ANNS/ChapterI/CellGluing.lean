module

public import ANNS.ChapterI.CellSubdivision

/-! # Transport glued along paths and on rectangular grids
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


variable {X G ι : Type*} [TopologicalSpace X] [Group G] {a b c : I}
    {w v : (I → X) → G} {p : I → X} {U : ι → Set X}

namespace Patches
variable (H : Patches U G)

def join (p : I → X) : G := if h : Continuous p then (H.exists_track h).choose 1 else 1

theorem join_of_track (hp : Continuous p) {f : I → G} (hf : H.Tracks p f 1) :
    f 0 * H.join p = f 1 := by
  let g := (H.exists_track hp).choose
  obtain ⟨hg,hs⟩ := (H.exists_track hp).choose_spec
  rw [join,dite_eq_left hp]
  apply H.endpoint hp (f := fun s ↦ f 0 * g s) _ hf
  · exact (congrArg (f 0 * ·) hg).trans (mul_one _)
  · intro a b hab hb i hi
    rw [mul_assoc,hs hab hb i hi]

theorem local_join (i : ι) (hp : Continuous p) (hu : ∀ t,p t ∈ U i) :
    H.join p = H.val i p := by
  obtain ⟨hf,h⟩ := (H.exists_track hp).choose_spec
  have he := h (a := 0) (b := 1) zero_le_one le_rfl i (fun s _ ↦ hu s)
  rw [hf,one_mul,seg_full] at he
  rw [join,dite_eq_left hp,he]

theorem join_sub (hp : Continuous p) {f : I → G} (hf : H.Tracks p f 1)
    (hab : a ≤ b) : f a * H.join (seg p a b) = f b := by
  have h : H.Tracks (seg p a b) (f ∘ Icc.convexComb a b) 1 := by
    intro s t hst _ i hi
    rw [seg_seg]
    apply hf (seg_mono hab hst) (le_one _) i
    intro z hz
    obtain ⟨r,hr⟩ := (show z ∈ range (Icc.convexComb (Icc.convexComb a b s)
        (Icc.convexComb a b t)) by
      rw [Path.range_subpathAux,uIcc_of_le (seg_mono hab hst)]
      exact hz)
    rw [←hr]
    have e := congrFun (seg_seg p a b s t) r
    exact (congrArg (· ∈ U i) e).mp (hi (seg_mem hst r))
  simpa only [comp_apply,Icc.convexComb_zero,Icc.convexComb_one] using
    H.join_of_track (continuous_seg hp a b) h

theorem join_cut (hp : Continuous p) (hab : a ≤ b) (hbc : b ≤ c) :
    H.join (seg p a b) * H.join (seg p b c) = H.join (seg p a c) := by
  obtain ⟨f,_,h⟩ := H.exists_track hp
  apply mul_left_cancel (a := f a)
  rw [← mul_assoc,H.join_sub hp h hab,H.join_sub hp h hbc,H.join_sub hp h (hab.trans hbc)]

theorem join_const (x : X) : H.join (fun _ ↦ x) = 1 := by
  obtain ⟨i,hi⟩ := H.cover x
  exact (H.local_join i continuous_const (fun _ ↦ hi)).trans ((H.flat i).const x hi)

/-- A square can be subdivided in both variables using one common grid. -/
theorem rect (F : I × I → X) (hF : Continuous F) :
    H.join (fun t ↦ F (t,0)) * H.join (fun t ↦ F (1,t)) =
    H.join (fun t ↦ F (0,t)) * H.join (fun t ↦ F (t,1)) := by
  obtain ⟨t,ht,hm,⟨N,hN⟩,hs⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
      (c := fun i ↦ F ⁻¹' U i) (fun i ↦ (H.op i).preimage hF)
      (fun z _ ↦ mem_iUnion.mpr (H.cover (F z)))
  have hm' (n : ℕ) : t n ≤ t (n+1) := hm (Nat.le_succ n)
  let A := fun y x x' ↦ H.join (seg (fun s ↦ F (s,y)) x x')
  let B := fun x y y' ↦ H.join (seg (fun s ↦ F (x,s)) y y')
  have ha (y x x' x'' : I) (h : x ≤ x') (h' : x' ≤ x'') :
      A y x x' * A y x' x'' = A y x x'' := H.join_cut (by fun_prop) h h'
  have hb (x y y' y'' : I) (h : y ≤ y') (h' : y' ≤ y'') :
      B x y y' * B x y' y'' = B x y y'' := H.join_cut (by fun_prop) h h'
  have small (n m : ℕ) :
      A (t m) (t n) (t (n+1)) * B (t (n+1)) (t m) (t (m+1)) =
      B (t n) (t m) (t (m+1)) * A (t (m+1)) (t n) (t (n+1)) := by
    obtain ⟨i,hi⟩ := hs n m
    let R := fun z : I × I ↦ F (Icc.convexComb (t n) (t (n+1)) z.1,
        Icc.convexComb (t m) (t (m+1)) z.2)
    have hr : Continuous R := by unfold R; fun_prop
    have hp (z : I × I) : R z ∈ U i := hi ⟨seg_mem (hm' n) _,seg_mem (hm' m) _⟩
    have e := (H.flat i).square R hr hp
    rw [← H.local_join i (by fun_prop) (fun s ↦ hp (s,0)),
        ← H.local_join i (by fun_prop) (fun s ↦ hp (1,s)),
        ← H.local_join i (by fun_prop) (fun s ↦ hp (0,s)),
        ← H.local_join i (by fun_prop) (fun s ↦ hp (s,1))] at e
    simp only [R,Icc.convexComb_zero,Icc.convexComb_one] at e
    exact e
  have row (n m : ℕ) : A (t m) 0 (t n) * B (t n) (t m) (t (m+1)) =
      B 0 (t m) (t (m+1)) * A (t (m+1)) 0 (t n) := by
    induction n with
    | zero => simp [ht,A,H.join_const]
    | succ n ih =>
      rw [← ha _ 0 _ _ bot_le (hm' n),mul_assoc,small n m,← mul_assoc,ih,mul_assoc,
        ha _ 0 _ _ bot_le (hm' n)]
  have col (m : ℕ) : A 0 0 (t N) * B (t N) 0 (t m) =
      B 0 0 (t m) * A (t m) 0 (t N) := by
    induction m with
    | zero => simp [ht,B,H.join_const]
    | succ m ih =>
      rw [← hb _ 0 _ _ bot_le (hm' m),← mul_assoc,ih,mul_assoc,row N m,← mul_assoc,
        hb _ 0 _ _ bot_le (hm' m)]
  simpa only [A,B,hN N le_rfl,seg_full] using col N

theorem flat_join : FlatOn univ H.join := ⟨fun x _ ↦ H.join_const x,fun F hF _ ↦ H.rect F hF⟩

end Patches

end ANNS.AlgebraicTopology.Cell
