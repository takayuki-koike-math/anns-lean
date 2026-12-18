module

public import Oka.PointExtension

/-! Generating a coherent module on a neighbourhood of a compact set by finitely many global sections. -/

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


def tail (E : Exhaustion R D) (m : ℕ) : Exhaustion R D where
  K n := E.K (m+n)
  L n := E.L (m+n)
  brick _ := E.brick _
  inner _ := E.inner _
  outer _ := E.outer _
  cover x := by
    obtain ⟨n,h⟩ := E.cover x
    exact ⟨n,E.mono (Nat.le_add_left _ _) h⟩

theorem global_near (E : Exhaustion R D) (h : Coherent (OX D) M) (p : D)
    (hp : p.val ∈ E.K 0) :
    ∃ (J : Type) (_ : Fintype J) (f : J → Vec M Unit (⊤ : Opens D)) (U : Opens D),
      p ∈ U ∧ Spans (all M) le_top (cutRows (le_top (a := U)) f) := by
  let e := (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv
  obtain ⟨F⟩ := frames E h
  let g := F.gen 0
  have hg : Spans (all M) le_top g := (F.span 0).restrict _
  have hp' := mem_region.mp (E.inner 0 hp)
  have he (r : F.J 0) : ∃ s : Vec M Unit (⊤ : Opens D), Fits p g r s := by
    obtain ⟨s,b,hs⟩ := point_global e p E h (F.g 0 r)
    change rest M _ s = g r - correction e p b at hs
    obtain ⟨T,ht,i,c,hc⟩ := Lifts.represent_many (on_brick D (E.brick 0)).2 h
      (E.inner 0) hg (s := b) (fun _ => trivial)
    let d := ∑ l, res (le_top (a := T)) (coords e p.val D l) • c l
    refine ⟨s,T,i,le_top,mem_region.mp (ht hp),Pi.single r 1 - d,?_,?_⟩
    · have h' := congrArg (rest M i) hs
      rw [rest_rest,map_sub,rest_correction] at h'
      rw [h',map_sub,combine_single]
      simp only [d,map_sum,map_smul,hc,correction,cutRows]
    · intro k
      have hd : eval ⟨p,mem_region.mp (ht hp)⟩ (d k) = 0 := by
        simp [d,Finset.sum_apply,eval_coords,coord]
      rw [Pi.sub_apply,map_sub,hd,sub_zero,Pi.single_apply]
      by_cases hr : r = k
      · subst k; simp
      · simp [hr,Ne.symm hr]
  choose f hf using he
  obtain ⟨T,i,j,hpT,m,he',hm⟩ := fits_common hp' (show p ∈ (⊤ : Opens D) from trivial) hf
  obtain ⟨S,k,hs,hg'⟩ := (hg.restrict i).changed (f := cutRows j f) (fun _ => trivial)
    m he' hpT hm
  rw [cut_cut] at hg'
  exact ⟨_,_,f,S,hs,hg'⟩

theorem global_compact (E : Exhaustion R D) (h : Coherent (OX D) M)
    {C : Set D} (hc : IsCompact C) :
    ∃ (J : Type) (_ : Fintype J) (f : J → Vec M Unit (⊤ : Opens D)) (U : Opens D),
      C ⊆ U ∧ Spans (all M) le_top (cutRows (le_top (a := U)) f) := by
  choose m hm using E.cover
  choose J fj g W hw hg using fun x => global_near (tail E (m x+1)) h x
    (E.outer (m x) (mem_region.mpr (hm x)))
  obtain ⟨S,hS⟩ := hc.elim_finite_subcover (fun x => (W x : Set D)) (fun _ => (W _).isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x,hw x⟩)
  let Z := iSup (fun x : S => W x.val)
  have hz : C ⊆ Z := by
    intro p hp
    obtain ⟨x,hx,hxp⟩ := mem_iUnion₂.mp (hS hp)
    exact Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hxp⟩
  let : ∀ x : S, Fintype (J x.val) := fun x => fj x.val
  let f : (Σ x : S, J x.val) → Vec M Unit (⊤ : Opens D) := fun r => g r.1.val r.2
  refine ⟨_,inferInstance,f,Z,hz,fun _ => trivial,?_⟩
  intro T t s _ p hp
  obtain ⟨x,hx⟩ := Opens.mem_iSup.mp (t hp)
  have hl := (hg x.val).enlarge (cutRows (le_top (a := W x.val)) f)
    (fun _ => trivial) (fun j => ⟨⟨x,j⟩,rfl⟩)
  let a : T ⊓ W x.val ≤ T := inf_le_left
  obtain ⟨B,c,hc',d,hd⟩ := hl.2 inf_le_right (rest M a s) trivial p ⟨hp,hx⟩
  rw [cut_cut,rest_rest] at hd
  exact ⟨B,c.trans a,hc',d,by rwa [cut_cut]⟩

end Oka.Cartan.Sec
