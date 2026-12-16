module

public import Oka.SectionSplit

/-! The relation system on a brick removes the obstruction to gluing local coefficients. -/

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


variable [Fintype I] [Fintype J] {g : J → Vec M I U} {s : Vec M I U}

omit [FiniteDimensional ℂ V] [Fintype I] in
theorem Represented.shrink (h : Represented g s K) (i : W ≤ U) (hw : K ⊆ region W) :
    ∃ X : Opens D, K ⊆ region X ∧ ∃ j : X ≤ W,
      ∃ b : Row J X, combine (cutRows (j.trans i) g) b = rest M (j.trans i) s := by
  obtain ⟨Y,hy,k,b,hb⟩ := h
  have he := congrArg (rest M (inf_le_left (a := Y) (b := W))) hb
  exact ⟨Y ⊓ W,by rw [region_inf]; exact subset_inter hy hw,inf_le_right,
    pull inf_le_left b,by rwa [rest_combine,cut_cut,rest_rest] at he⟩

omit [FiniteDimensional ℂ V] [Fintype I] in
theorem combine_equal (g : J → Vec M I U) (s : Vec M I U)
    (i : W ≤ U) (j : T ≤ U) (a : Row J W) (b : Row J T)
    (ha : combine (cutRows i g) a = rest M i s)
    (hb : combine (cutRows j g) b = rest M j s)
    (he : rest (unit D) (inf_le_left (a := W) (b := T)) a =
          rest (unit D) inf_le_right b) :
    ∃ c : Row J (W ⊔ T), combine (cutRows (sup_le i j) g) c = rest M (sup_le i j) s := by
  obtain ⟨c,hc,hc'⟩ := vec_glue (M := unit D) a b he
  change pull le_sup_left c = a at hc
  change pull le_sup_right c = b at hc'
  refine ⟨c,vec_eq (U := W) (W := T) ?_ ?_⟩
  · rwa [rest_combine,rest_rest,cut_cut,hc]
  · rwa [rest_combine,rest_rest,cut_cut,hc']

omit [Fintype I] in
theorem join_codes (ha : Brick R A) (hb : Brick R B) (hm : MatrixSplits A B)
    (hl : Lifts D (A ∩ B))
    (hA : Represented g s A) (hB : Represented g s B)
    {C : Opens D} {i : C ≤ U} {L : Type} [Fintype L]
    {d : L → Vec (unit D) J C} (hd : Spans (relations g) i d)
    (hca : A ⊆ region C) (hcb : B ⊆ region C) : Represented g s (A ∪ B) := by
  obtain ⟨W,hw,j,a,ea⟩ := hA.shrink i hca
  obtain ⟨T,ht,k,b,eb⟩ := hB.shrink i hcb
  let v : Row J (W ⊓ T) := pull (inf_le_left (b := T)) a - pull (inf_le_right (a := W)) b
  have hv : (relations g).ok (inf_le_left.trans (j.trans i) : W ⊓ T ≤ U) v := by
    change combine (cutRows (inf_le_left.trans (j.trans i) : W ⊓ T ≤ U) g) v = 0
    unfold v
    have e := congrArg (rest M (inf_le_left (a := W) (b := T))) ea
    have e' := congrArg (rest M (inf_le_right (a := W) (b := T))) eb
    rw [rest_combine,cut_cut,rest_rest] at e e'
    rw [map_sub,e,e',sub_self]
  obtain ⟨X,Z,hx,hz,u,u',l,r,t,e⟩ := (split_at hl (structureSheaf_coherent D)
    hm ha.compact hb.compact hw ht (by rw [region_inf]; exact inter_subset_inter hw ht)
    inf_le_left inf_le_right (hd.restrict j) (hd.restrict k) hv).over
  let w : Row J X := combine (cutRows u (cutRows j d)) r
  let z : Row J Z := combine (cutRows u' (cutRows k d)) t
  have hw' : combine (cutRows (u.trans (j.trans i)) g) w = 0 :=
    (relations g).ok_combine ((hd.restrict j).restrict u).1 r
  have hz' : combine (cutRows (u'.trans (k.trans i)) g) z = 0 :=
    (relations g).ok_combine ((hd.restrict k).restrict u').1 t
  refine ⟨X ⊔ Z,by rw [region_sup]; exact union_subset_union hx hz,
    sup_le (u.trans (j.trans i)) (u'.trans (k.trans i)),
    combine_equal g s (u.trans (j.trans i)) (u'.trans (k.trans i)) (pull u a - w) (pull u' b - z) ?_ ?_ ?_⟩
  · rw [map_sub,hw',sub_zero]
    have h := congrArg (rest M u) ea
    rwa [rest_combine,cut_cut,rest_rest] at h
  · rw [map_sub,hz',sub_zero]
    have h := congrArg (rest M u') eb
    rwa [rest_combine,cut_cut,rest_rest] at h
  · change rest (unit D) inf_le_left w - rest (unit D) inf_le_right z =
      rest (unit D) l (rest (unit D) inf_le_left a - rest (unit D) inf_le_right b) at e
    rw [map_sub,rest_rest,rest_rest] at e
    have hh (c : Vec (unit D) J X) (d : Vec (unit D) J Z)
        (hcd : rest (unit D) (inf_le_left (a := X) (b := Z)) c - rest (unit D) inf_le_right d =
          rest (unit D) (l.trans inf_le_left) a - rest (unit D) (l.trans inf_le_right) b) :
        rest (unit D) (inf_le_left (b := Z)) (rest (unit D) u a - c) =
        rest (unit D) (inf_le_right (a := X)) (rest (unit D) u' b - d) := by
      rw [map_sub,map_sub,rest_rest,rest_rest]
      exact sub_eq_sub_iff_sub_eq_sub.mp hcd.symm
    exact hh w z e

theorem lifts_of_generators (hK : Brick R K) (h : HasGenerators D K)
    (ih : ∀ L, Brick R L → height L < height K → Lifts D L) : Lifts D K := by
  intro M hM I J fi fj U hu g s hs
  obtain ⟨C,i,hc,L,fl,d,hd⟩ := h (structureSheaf_coherent D) hu
    (relations g) (relations_finite hM g)
  apply hK.patch (Represented g s)
  · intro S hS h'
    rcases S.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · refine ⟨⊥,empty_subset _,bot_le,0,?_⟩
      funext u
      exact empty_eq M (fun _ h => h) _ _
    · exact h'.eq_singleton_of_mem hp ▸ hs p (hS hp)
  · rintro _ _ _ ⟨W,hw,j,b,hb⟩
    exact ⟨region W,region_open W,hw,fun _ he => ⟨W,he,j,b,hb⟩⟩
  · intro A a B b ha hb _ hm hl hA hB
    exact join_codes ha hb hm (ih _ (ha.inter hb) hl) hA hB hd (a.trans hc) (b.trans hc)

end Oka.Cartan.Sec
