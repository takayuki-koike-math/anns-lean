module

public import Oka.PointCoefficients
public import Oka.SectionSplit

/-! The additive splitting with a point interpolation condition on one side. -/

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

variable [Fintype J] [Fintype L]
variable {P : Sys M I Y} {a : U ≤ Y} {b : W ≤ Y}
variable {g : J → Vec M I U} {h : L → Vec M I W} {p : D} {s t : Vec M I T}

def ZeroSplit (p : D) (g : J → Vec M I U) (h : L → Vec M I W)
    (s : Vec M I T) (A B : Set V) :=
  ∃ X Z : Opens D, A ⊆ region X ∧ B ⊆ region Z ∧
    ∃ (i : X ≤ U) (j : Z ≤ W) (k : X ⊓ Z ≤ T) (u : Row J X) (v : Row L Z),
      (∀ hp : p ∈ X, ∀ r, eval ⟨p,hp⟩ (u r) = 0) ∧
      combine (cutRows (inf_le_left.trans i) g) (pull inf_le_left u) -
        combine (cutRows (inf_le_right.trans j) h) (pull inf_le_right v) = rest M k s

omit [FiniteDimensional ℂ V]

theorem SplitAt.scale (h' : SplitAt g h s A B) (c : RingOn (⊤ : Opens D))
    (hc : eval ⟨p,trivial⟩ c = 0) :
    ZeroSplit p g h (res (le_top (a := T)) c • s) A B := by
  obtain ⟨X,Z,hx,hz,i,j,k,u,v,he⟩ := h'
  refine ⟨X,Z,hx,hz,i,j,k,res (le_top (a := X)) c • u,res (le_top (a := Z)) c • v,?_,?_⟩
  · intro hp r
    rw [Pi.smul_apply,smul_eq_mul,map_mul,eval_res,hc,zero_mul]
  · have hh {Y : Opens D} {I : Type} {Q : Opens D} (l : Y ≤ Q) (w : Row I Q) :
        pull l (res (le_top (a := Q)) c • w) = res (le_top (a := Y)) c • pull l w := by
      funext r
      simp only [pull,Pi.smul_apply,smul_eq_mul,map_mul,res_res]
    rw [hh,hh,map_smul,map_smul,← smul_sub,he,rest_smul,res_res]

theorem ZeroSplit.add (hs : ZeroSplit p g h s A B) (ht : ZeroSplit p g h t A B) :
    ZeroSplit p g h (s+t) A B := by
  obtain ⟨X,Z,hx,hz,i,j,k,u,v,hu,he⟩ := hs
  obtain ⟨X',Z',hx',hz',i',j',k',u',v',hu',he'⟩ := ht
  let Y := (X ⊓ X') ⊓ (Z ⊓ Z')
  have l : Y ≤ X ⊓ Z := inf_le_inf inf_le_left inf_le_left
  have r : Y ≤ X' ⊓ Z' := inf_le_inf inf_le_right inf_le_right
  refine ⟨X ⊓ X',Z ⊓ Z',by rw [region_inf]; exact subset_inter hx hx',
    by rw [region_inf]; exact subset_inter hz hz',inf_le_left.trans i,inf_le_left.trans j,l.trans k,
    pull inf_le_left u + pull inf_le_right u',pull inf_le_left v + pull inf_le_right v',?_,?_⟩
  · intro hp a
    simp only [Pi.add_apply,pull,map_add,eval_res,hu,hu',add_zero]
  · have h1 := congrArg (rest M l) he
    have h2 := congrArg (rest M r) he'
    rw [map_sub,rest_combine,rest_combine,pull_pull,pull_pull,cut_cut,cut_cut,rest_rest] at h1 h2
    have hh {I : Type} {C G : Opens D} (i : C ≤ G) (a b : Row I G) :
        pull i (a+b) = pull i a + pull i b := funext fun _ => map_add _ _ _
    rw [hh,hh,pull_pull,pull_pull,pull_pull,pull_pull,map_add,map_add,map_add,← h1,← h2]
    abel

theorem zero_split (ha : IsCompact A) (hb : IsCompact B)
    (hu : A ⊆ region U) (hw : B ⊆ region W) (ht : A ∩ B ⊆ region T) :
    ZeroSplit p g h (0 : Vec M I T) A B := by
  obtain ⟨X,Z,hx,hz,i,j,k⟩ := shrink_overlap ha hb hu hw ht
  refine ⟨X,Z,hx,hz,i,j,k,0,0,fun _ _ => map_zero _,?_⟩
  have hh {I : Type} {C G : Opens D} (i : C ≤ G) :
      pull i (0 : Row I G) = 0 := funext fun _ => map_zero _
  rw [hh,hh,map_zero,map_zero,sub_zero,map_zero]

include p in
theorem ZeroSplit.sum {H : Type} (ha : IsCompact A) (hb : IsCompact B)
    (hu : A ⊆ region U) (hw : B ⊆ region W) (ht : A ∩ B ⊆ region T)
    (f : H → Vec M I T) (hs : ∀ i, ZeroSplit p g h (f i) A B) (S : Finset H) :
    ZeroSplit p g h (∑ i ∈ S, f i) A B := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_split ha hb hu hw ht
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hs i).add ih

end Oka.Cartan.Sec
