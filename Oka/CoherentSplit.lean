module

public import Oka.BrickGenerators

/-! Cousin splitting for an arbitrary coherent sheaf using the compact generator theorem. -/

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


abbrev ab (M : Mod D) : AbSheaf D := (SheafOfModules.toSheaf _).obj M
abbrev col {M : Mod D} {U : Opens D} (s : ASec (ab M) U) : Vec M Unit U := fun _ => s

omit [FiniteDimensional ℂ V] in
theorem rest_col (s : ASec (ab M) U) (i : W ≤ U) :
    rest M i (col (M := M) s) = col (M := M) (rr (ab M) i s) := rfl

variable [Fintype J]

theorem split_row (ha : IsCompact A) (hb : IsCompact B) (h : Splits A B)
    (hu : A ⊆ region U) (hw : B ⊆ region W) (ht : A ∩ B ⊆ region T)
    (s : Row J T) :
    ∃ X Z : Opens D, A ⊆ region X ∧ B ⊆ region Z ∧ X ≤ U ∧ Z ≤ W ∧
      ∃ (k : X ⊓ Z ≤ T) (u : Row J X) (v : Row J Z),
        pull k s = pull inf_le_left u - pull inf_le_right v := by
  choose f g hf hg he using fun j => h (fn (s j)) ((analytic_fn _).mono ht)
  obtain ⟨Y,hy,i,a,ea⟩ := rows_near hu hf
  obtain ⟨S,hs,j,b,eb⟩ := rows_near hw hg
  obtain ⟨C,hc,l,hl⟩ := neighborhood (C := {x | ∀ j, fn (s j) x = f j x - g j x}) ht
    (fun x hx => eventually_all.mpr fun j => he j x hx)
  obtain ⟨X,Z,hx,hz,r,t,k⟩ := shrink_overlap ha hb hy hs hc
  refine ⟨X,Z,hx,hz,r.trans i,t.trans j,k.trans l,pull r a,pull t b,?_⟩
  funext q
  apply ext
  intro x
  simp only [Pi.sub_apply,pull,res_res]
  rw [eval_fn,map_sub,
    eval_res,eval_res,ea,eb]
  exact hl (region_mono k (mem_region.mpr x.property)) q

theorem coherent_split (R : Axes V) (hM : Coherent (OX D) M) : Splittable R (ab M) := by
  intro A B ha hb hab h U W hu hw s
  have hd : A ∪ B ⊆ region (⊤ : Opens D) :=
    union_subset (hu.trans (region_mono le_top)) (hw.trans (region_mono le_top))
  obtain ⟨Y,i,hy,J,fj,g,hg⟩ := (on_brick D hab).1 hM hd (all M) (all_finite hM.1)
  let T := (U ⊓ W) ⊓ Y
  have it : T ≤ U ⊓ W := inf_le_left
  have jt : T ≤ Y := inf_le_right
  have ht : A ∩ B ⊆ region T := by
    unfold T
    rw [region_inf,region_inf]
    exact subset_inter (inter_subset_inter hu hw) (inter_subset_left.trans (subset_union_left.trans hy))
  obtain ⟨C,hc,k,b,he⟩ := Lifts.represent (on_brick D (ha.inter hb)).2 hM ht (hg.restrict jt)
    (s := rest M it (col (M := M) s)) trivial
  have hau : A ⊆ region (U ⊓ Y) := by rw [region_inf]; exact subset_inter hu (subset_union_left.trans hy)
  have hbw : B ⊆ region (W ⊓ Y) := by rw [region_inf]; exact subset_inter hw (subset_union_right.trans hy)
  obtain ⟨X,Z,hx,hz,r,t,l,u,v,e⟩ := split_row ha.compact hb.compact h hau hbw hc b
  let F := combine (cutRows (r.trans inf_le_right) g) u
  let G := combine (cutRows (t.trans inf_le_right) g) v
  have hh := congrArg (rest M l) he
  simp only [rest_combine,cut_cut,rest_rest,e,map_sub] at hh
  have hh' : rest M inf_le_left F - rest M inf_le_right G =
      rest M (l.trans (k.trans it)) (col (M := M) s) := by
    unfold F G
    rw [rest_combine,rest_combine,cut_cut,cut_cut]
    exact hh
  exact ⟨X,Z,hx,hz,r.trans inf_le_left,t.trans inf_le_left,F (),G (),congrFun hh'.symm ()⟩

theorem coherent_higher (E : Exhaustion R D) (hM : Coherent (OX D) M) (n : ℕ) :
    Subsingleton ((ab M).H (n+2)) := Splittable.higher E (coherent_split R hM) n

end Oka.Cartan.Sec
