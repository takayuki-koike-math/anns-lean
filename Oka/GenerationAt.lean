module

public import Oka.SpanChange
public import Oka.PointRows

/-! Generators on an entire brick spanning near a chosen point. -/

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

def GeneratedAt (P : Sys M I Y) (K : Set V) (p : V) :=
  ∃ (U : Opens D) (i : U ≤ Y), K ⊆ region U ∧
    ∃ (J : Type) (_ : Fintype J) (g : J → Vec M I U), (∀ j, P.ok i (g j)) ∧
    ∃ W : Opens D, ∃ k : W ≤ U, p ∈ region W ∧ Spans P (k.trans i) (cutRows k g)

omit [FiniteDimensional ℂ V] in
theorem fits_common {f : J → Vec M I W} (hu : p ∈ U) (hw : p ∈ W)
    (hf : ∀ j, Fits p g j (f j)) :
    ∃ T : Opens D, ∃ (i : T ≤ U) (j : T ≤ W) (hp : p ∈ T) (m : J → Row J T),
      (∀ l, combine (cutRows i g) (m l) = rest M j (f l)) ∧
      ∀ r l, eval ⟨p,hp⟩ (m r l) = if r = l then 1 else 0 := by
  let E := fun r {T : Opens D} (i : T ≤ U ⊓ W) (d : Row J T) =>
    combine (cutRows (i.trans inf_le_left) g) d = rest M (i.trans inf_le_right) (f r) ∧
      ∀ hp : p ∈ T, ∀ l, eval ⟨p,hp⟩ (d l) = if r = l then 1 else 0
  have hi : {p.val} ⊆ region (U ⊓ W) := singleton_subset_iff.mpr (mem_region.mpr ⟨hu,hw⟩)
  have he : ∀ r, ∃ T : Opens D, {p.val} ⊆ region T ∧ ∃ i : T ≤ U ⊓ W, ∃ d, E r i d := by
    intro r
    obtain ⟨T,i,j,hp,d,hd,hv⟩ := hf r
    exact ⟨T,singleton_subset_iff.mpr (mem_region.mpr hp),le_inf i j,d,hd,fun _ => hv⟩
  have hr : ∀ {T W' : Opens D} (j : W' ≤ T) (k : T ≤ U ⊓ W) r c,
      E r k c → ∃ d, E r (j.trans k) d := by
    rintro T W' j k r d ⟨hd,hv⟩
    have hh := congrArg (rest M j) hd
    rw [rest_combine,cut_cut,rest_rest] at hh
    exact ⟨pull j d,hh,fun hp => hv (j hp)⟩
  obtain ⟨T,ht,i,m,hm⟩ := many hi (C := Row J) E hr he
  have hp := mem_region.mp (ht (mem_singleton _))
  exact ⟨T,i.trans inf_le_left,i.trans inf_le_right,hp,m,fun l => (hm l).1,fun r => (hm r).2 hp⟩

theorem gen_at_of_fits {f : J → Vec M I W} (hg : Spans P a g) (hp : p ∈ U)
    (hk : K ⊆ region W) (hpk : p.val ∈ K)
    (hf : ∀ j, P.ok b (f j) ∧ Fits p g j (f j)) :
    GeneratedAt P K p.val := by
  obtain ⟨T,i,j,hpt,m,he,hm⟩ := fits_common hp (mem_region.mp (hk hpk)) (f := f)
    (fun r => (hf r).2)
  obtain ⟨S,k,hs,h⟩ := (hg.restrict i).changed (f := cutRows j f)
    (fun r => P.restrict (hf r).1 j) m he hpt hm
  rw [cut_cut] at h
  exact ⟨W,b,hk,J,_,f,fun r => (hf r).1,S,k.trans j,mem_region.mpr hs,h⟩

theorem generate_left [Fintype I] (hl : Lifts D (A ∩ B)) (hM : Coherent (OX D) M)
    (hm : MatrixSplits A B) (ha : IsCompact A) (hb : IsCompact B)
    (hg : Generated P A) (hh : Generated P B) (x : V) (hx : x ∈ A) :
    GeneratedAt P (A ∪ B) x := by
  obtain ⟨U,a,hu,J,fj,g,hg⟩ := hg
  obtain ⟨W,b,hw,L,fl,h,hh⟩ := hh
  obtain ⟨p,hp,rfl⟩ := hu hx
  let C := fun r {T : Opens D} (i : T ≤ Y) (s : Vec M I T) =>
    P.ok i s ∧ (p ∈ T → Fits p g r s)
  have he (r) : ∃ T : Opens D, A ∪ B ⊆ region T ∧ ∃ i : T ≤ Y, ∃ s, C r i s := by
    obtain ⟨X,hx,k,s,hs,h⟩ := fit hl hM hm ha hb hu hw hg hh hx r
    exact ⟨X,hx,k,s,hs,fun _ => h⟩
  have hr : ∀ {T W' : Opens D} (j : W' ≤ T) (k : T ≤ Y) r s, C r k s → ∃ t, C r (j.trans k) t :=
    fun j _ _ s hs => ⟨rest M j s,P.restrict hs.1 j,fun ht => (hs.2 (j ht)).restrict j ht⟩
  have hc := union_subset (hu.trans (region_mono a)) (hw.trans (region_mono b))
  obtain ⟨T,ht,i,f,hf⟩ := many hc (C := Vec M I) C hr he
  exact gen_at_of_fits (b := i) (f := f) hg hp ht (.inl hx)
    (fun r => ⟨(hf r).1,(hf r).2 (mem_region.mp (ht (.inl hx)))⟩)

end Oka.Cartan.Sec
