module

public import Oka.FrameMerge

/-! Finite comparisons for bounded sheaf complexes with coherent cohomology in each degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T O : Opens Y} {p : Y} {I J L K : Type}
variable {C : Tower R} {n m : ℕ} {P : Columns (C.X n) U J}

def HasModels (C : Tower R) (O : Opens Y) : Prop :=
  ∀ n, ∃ M : SheafOfModules.{0} R, Coherent R M ∧
    Nonempty (Model (C.d n) (C.d (n+1)) M O)

def Bounded (C : Tower R) (m : ℕ) : Prop :=
  ∀ i ≥ m, ∀ V : Opens Y, Subsingleton (Sec (C.X i) V)

inductive LocalTail (C : Tower R) (O : Opens Y) :
    ∀ (n : ℕ) {U : Opens Y} {J : Type}, Columns (C.X n) U J → Prop
  | top (n : ℕ) (h : Bounded C n) : LocalTail C O n (initial _ O)
  | cons {n : ℕ} {U V : Opens Y} {J : Type} {P : Columns (C.X (n+1)) U J}
      {i : V ≤ U} {Q : Columns (C.X n) V P.I}
      (s : LocalFrame (C.before n) (C.d n) P i Q)
      (r : LocalTail C O (n+1) P) : LocalTail C O n Q

theorem LocalTail.le (h : LocalTail C O n P) : U ≤ O := by
  induction h with
  | top => exact le_rfl
  | @cons _ _ _ _ _ i _ _ _ ih => exact i.trans ih

theorem LocalTail.finite (h : LocalTail C O n P) : Nonempty (Fintype J) := by
  cases h with
  | top => exact ⟨inferInstance⟩
  | cons => exact ⟨inferInstance⟩

theorem LocalTail.compatible (h : LocalTail C O n P) : Compatible (C.d n) P := by
  cases h with
  | top =>
    intro V i a ha
    simp [lin,initial]
  | cons s _ =>
    intro V k a ha
    exact cycle_lin s.1 k a ha

theorem HasModels.frame (hc : HasModels C O) (hr : Coherent R (SheafOfModules.unit R))
    {P : Columns (C.X (n+1)) U J} (h : LocalTail C O (n+1) P) (hp : p ∈ U) :
    ∃ (V : Opens Y) (i : V ≤ U) (Q : Columns (C.X n) V P.I),
      p ∈ V ∧ LocalFrame (C.before n) (C.d n) P i Q := by
  obtain ⟨fJ⟩ := h.finite
  obtain ⟨N,hn,⟨G⟩⟩ := hc n
  cases n with
  | succ n =>
    obtain ⟨M,hm,⟨H⟩⟩ := hc n
    exact make_frame hr H hm G hn h.le h.compatible hp
  | zero =>
    obtain ⟨V,i,Q,hv,g⟩ := lift_generators hr G hn h.le h.compatible hp
    refine ⟨V,i,Q,hv,g.1,?_⟩
    intro W k x a ha q hq
    obtain ⟨T,j,ht,c,e⟩ := g.2 k x a ha q hq
    refine ⟨T,j,ht,c,rst _ j x - lin Q.s (j.trans k) c,?_,e.symm⟩
    exact (sub_add_cancel _ _).symm

theorem HasModels.descend (hc : HasModels C O) (hr : Coherent R (SheafOfModules.unit R))
    (hb : Bounded C m) (hp : p ∈ O) (n : ℕ) :
    ∃ (U : Opens Y) (J : Type) (P : Columns (C.X n) U J),
      p ∈ U ∧ LocalTail C O n P := by
  have hn : n ≤ m + n := Nat.le_add_left _ _
  generalize he : m + n = l at hn
  have hl : Bounded C l := fun i h => hb i (le_trans (by omega) h)
  clear he
  induction hn using Nat.decreasingInduction with
  | self => exact ⟨O,Empty,_,hp,.top _ hl⟩
  | of_succ n _ ih =>
    obtain ⟨U,J,P,hu,r⟩ := ih
    obtain ⟨V,i,Q,hv,s⟩ := hc.frame hr r hu
    exact ⟨V,P.I,Q,hv,.cons s r⟩
end Oka.Grauert.Perfect
