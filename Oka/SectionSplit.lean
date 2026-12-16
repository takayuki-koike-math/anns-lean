module

public import Oka.RingRows

/-! Splitting a section across a seam using generators on both sides. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan.Sec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open AnalyticSheaf Transfer
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W T Y : Opens D}
variable {I J L : Type}
variable {M : Mod D}


variable [Fintype I] [Fintype J] [Fintype L]
variable {P : Sys M I Y} {a : U ≤ Y} {b : W ≤ Y}
variable {g : J → Vec M I U} {h : L → Vec M I W}

omit [FiniteDimensional ℂ V] in
theorem transition (hL : Lifts D K) (hM : Coherent (OX D) M) (ht : K ⊆ region T)
    (i : T ≤ U) (j : T ≤ W)
    (hg : Spans P a g) (hh : Spans P b h)
    {s : Vec M I T} (hs : P.ok (i.trans a) s) :
    ∃ X : Opens D, K ⊆ region X ∧ ∃ k : X ≤ T,
      ∃ (m : L → Row J X) (n : J → Row L X) (f : Row L X),
        (∀ l, combine (cutRows (k.trans i) g) (m l) = rest M (k.trans j) (h l)) ∧
        (∀ r, combine (cutRows (k.trans j) h) (n r) = rest M (k.trans i) (g r)) ∧
        combine (cutRows (k.trans j) h) f = rest M k s := by
  obtain ⟨X,hx,x,m,hm⟩ := hL.represent_many hM ht (hg.restrict i) (hh.restrict j).1
  obtain ⟨Z,hz,z,n,hn⟩ := hL.represent_many hM ht (hh.restrict j) (hg.restrict i).1
  obtain ⟨Q,hq,q,f,hf⟩ := hL.represent hM ht (hh.restrict j) hs
  let B := X ⊓ Z ⊓ Q
  have k : B ≤ X := inf_le_left.trans inf_le_left
  have u : B ≤ Z := inf_le_left.trans inf_le_right
  have v : B ≤ Q := inf_le_right
  refine ⟨B,?_,v.trans q,fun l => pull k (m l),fun r => pull u (n r),pull v f,?_,?_,?_⟩
  · unfold B
    rw [region_inf,region_inf]
    exact subset_inter (subset_inter hx hz) hq
  · intro l
    have e := congrArg (rest M k) (hm l)
    simp only [rest_combine,cut_cut,cutRows,rest_rest] at e
    exact e
  · intro l
    have e := congrArg (rest M u) (hn l)
    simp only [rest_combine,cut_cut,cutRows,rest_rest] at e
    exact e
  · have e := congrArg (rest M v) hf
    rwa [rest_combine,cut_cut,cut_cut,rest_rest] at e

def SplitAt (g : J → Vec M I U) (h : L → Vec M I W)
    (s : Vec M I T) (A B : Set V) :=
  ∃ X Z : Opens D, A ⊆ region X ∧ B ⊆ region Z ∧
    ∃ (i : X ≤ U) (j : Z ≤ W) (k : X ⊓ Z ≤ T) (u : Row J X) (v : Row L Z),
      combine (cutRows (inf_le_left.trans i) g) (pull inf_le_left u) -
        combine (cutRows (inf_le_right.trans j) h) (pull inf_le_right v) = rest M k s

theorem split_at (hL : Lifts D (A ∩ B)) (hM : Coherent (OX D) M)
    (hm : MatrixSplits A B) (ha : IsCompact A) (hb : IsCompact B)
    (hu : A ⊆ region U) (hw : B ⊆ region W) (ht : A ∩ B ⊆ region T)
    (i : T ≤ U) (j : T ≤ W) (hg : Spans P a g) (hh : Spans P b h)
    {s : Vec M I T} (hs : P.ok (i.trans a) s) : SplitAt g h s A B := by
  obtain ⟨C,hc,l,m,n,f,em,en,ef⟩ := transition hL hM ht i j hg hh hs
  obtain ⟨X,Z,hx,hz,u,v,k,r,t,w,y,er,et⟩ := split_coeff hm ha hb hu hw hc m n f
  let G := cutRows (inf_le_left.trans u : X ⊓ Z ≤ U) g
  let H := cutRows (inf_le_right.trans v : X ⊓ Z ≤ W) h
  have e (q) : combine G (pull k (m q)) = H q := by
    have h' := congrArg (rest M k) (em q)
    rwa [rest_combine,cut_cut,rest_rest] at h'
  have e' (q) : combine H (pull k (n q)) = G q := by
    have h' := congrArg (rest M k) (en q)
    rwa [rest_combine,cut_cut,rest_rest] at h'
  have es : combine H (pull k f) = rest M (k.trans l) s := by
    have h' := congrArg (rest M k) ef
    rwa [rest_combine,cut_cut,rest_rest] at h'
  refine ⟨X,Z,hx,hz,u,v,k.trans l,r,t,?_⟩
  change combine G _ - combine H _ = _
  rw [sub_eq_iff_eq_add,← es,← map_add,et,er,map_add,map_add,map_sum,map_sum]
  simp only [map_smul,e,e']
  rw [← combine_def H,← combine_def G,add_comm]

omit [FiniteDimensional ℂ V] [Fintype I] in
theorem SplitAt.over {s : Vec M I T} (e : SplitAt g h s A B) :
    ∃ X Z : Opens D, A ⊆ region X ∧ B ⊆ region Z ∧
      ∃ (i : X ≤ U) (j : Z ≤ W) (k : X ⊓ Z ≤ T) (u : Row J X) (v : Row L Z),
        rest M inf_le_left (combine (cutRows i g) u) -
        rest M inf_le_right (combine (cutRows j h) v) = rest M k s := by
  obtain ⟨X,Z,hx,hz,i,j,k,u,v,e'⟩ := e
  exact ⟨X,Z,hx,hz,i,j,k,u,v,by rwa [rest_combine,rest_combine,cut_cut,cut_cut]⟩

end Oka.Cartan.Sec
