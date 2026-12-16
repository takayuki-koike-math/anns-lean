module

public import Oka.PointSplit

/-! Extending individual generators over both pieces with prescribed coefficients at a point. -/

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

def Fits (p : D) (g : J → Vec M I U) (r : J) {Q : Opens D} (t : Vec M I Q) :=
  ∃ T : Opens D, ∃ (i : T ≤ U) (j : T ≤ Q) (hp : p ∈ T) (d : Row J T),
    combine (cutRows i g) d = rest M j t ∧ ∀ l, eval ⟨p,hp⟩ (d l) = if r = l then 1 else 0

omit [FiniteDimensional ℂ V] in
theorem Fits.restrict {Q : Opens D} {r : J} {t : Vec M I Q}
    (he : Fits p g r t) (i : T ≤ Q) (hp : p ∈ T) : Fits p g r (rest M i t) := by
  obtain ⟨W,j,k,hw,d,hd,hh⟩ := he
  have e := congrArg (rest M (inf_le_left (a := W) (b := T))) hd
  rw [rest_combine,cut_cut,rest_rest] at e
  exact ⟨W ⊓ T,inf_le_left.trans j,inf_le_right,⟨hw,hp⟩,pull inf_le_left d,
    by rwa [rest_rest],fun l => hh l⟩

omit [FiniteDimensional ℂ V] in
theorem fit_of_split (hg : Spans P a g) (hh : Spans P b h) (hp : p.val ∈ A)
    (r : J) (c : Row L (⊤ : Opens D)) (i : T ≤ U) (j : T ≤ W)
    (he : ZeroSplit p g h (rest M i (g r) - combine (cutRows j h) (pull le_top c)) A B) :
    ∃ X : Opens D, A ∪ B ⊆ region X ∧ ∃ k : X ≤ Y,
      ∃ u : Vec M I X, P.ok k u ∧ Fits p g r u := by
  obtain ⟨X,Z,hx,hz,u,v,l,s,t,hs,e⟩ := he
  let f := fun q : J => (Pi.single r (1 : RingOn X) : Row J X) q - s q
  let m := pull (le_top (a := Z)) c - t
  have he' : rest M (inf_le_left (b := Z)) (combine (cutRows u g) f) =
      rest M (inf_le_right (a := X)) (combine (cutRows v h) m) := by
    change rest M _ (combine (cutRows u g) (Pi.single r 1 - s)) = _
    unfold m
    rw [map_sub,combine_single,map_sub,map_sub,map_sub]
    change rest M _ (rest M u (g r)) - _ = _
    rw [rest_rest,rest_combine,rest_combine,rest_combine,cut_cut,cut_cut,pull_pull]
    rw [map_sub,rest_rest,rest_combine,cut_cut,pull_pull] at e
    exact sub_eq_sub_iff_sub_eq_sub.mp e.symm
  obtain ⟨z,ex,ez⟩ := vec_glue _ _ he'
  refine ⟨X ⊔ Z,by rw [region_sup]; exact union_subset_union hx hz,
    sup_le (u.trans a) (v.trans b),z,?_,X,u,le_sup_left,mem_region.mp (hx hp),f,ex.symm,?_⟩
  · apply P.join
    · rw [ex]
      exact P.ok_combine (hg.restrict u).1 f
    · rw [ez]
      exact P.ok_combine (hh.restrict v).1 m
  · intro q
    simp only [f,map_sub,hs,sub_zero,Pi.single_apply]
    by_cases h : r = q
    · subst q; simp
    · simp [h,Ne.symm h]

variable [Fintype I]

theorem fit (hl : Lifts D (A ∩ B)) (hM : Coherent (OX D) M)
    (hm : MatrixSplits A B) (ha : IsCompact A) (hb : IsCompact B)
    (hu : A ⊆ region U) (hw : B ⊆ region W)
    (hg : Spans P a g) (hh : Spans P b h)
    (hp : p.val ∈ A) (r : J) :
    ∃ X : Opens D, A ∪ B ⊆ region X ∧ ∃ k : X ≤ Y,
      ∃ u : Vec M I X, P.ok k u ∧ Fits p g r u := by
  have ht : A ∩ B ⊆ region (U ⊓ W) := by rw [region_inf]; exact inter_subset_inter hu hw
  obtain ⟨Z,hz,j,c,he⟩ := hl.represent hM ht (hh.restrict inf_le_right)
    ((hg.restrict inf_le_left).1 r)
  let e := (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv
  obtain ⟨X,hx,k,f,m,hm'⟩ := row_rep e p.val hl hz c
  have hv := congrArg (rest M k) he
  rw [rest_combine,cut_cut,cut_cut,hm',map_add,map_sum] at hv
  simp only [map_smul] at hv
  let u : X ≤ U := (k.trans j).trans inf_le_left
  let v : X ≤ W := (k.trans j).trans inf_le_right
  apply fit_of_split hg hh hp r f u v
  have he' : rest M u (g r) - combine (cutRows v h) (pull le_top f) =
      ∑ l, res (le_top (a := X)) (coords e p.val D l) • combine (cutRows v h) (m l) := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    simpa only [cutRows,rest_rest] using hv.symm
  rw [he']
  apply ZeroSplit.sum ha hb hu hw hx
  intro l
  apply SplitAt.scale (split_at hl hM hm ha hb hu hw hx u v hg hh
    (P.ok_combine (hh.restrict v).1 (m l)))
  change coord e p.val l p.val = 0
  simp [coord]

end Oka.Cartan.Sec
