module

public import Oka.ThickeningB

/-! Local generation lifts through a nilpotent ideal. The proof uses finite sums on
neighbourhoods, so the conclusion concerns the actual module sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Thickening
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (D : Thickening R A)


theorem nearSpan_of_cut {g : I → Sec M U} {i : W ≤ U} {s : Sec M W} {k : T ≤ W}
    {hp : p ∈ W} {ht : p ∈ T} (h : rst M k s ∈ nearSpan M g (k.trans i) p ht) :
    s ∈ nearSpan M g i p hp := by
  obtain ⟨V,j,hv,he⟩ := h
  exact ⟨V,j.trans k,hv,by simpa only [rst_rst] using he⟩

variable [Fintype I] {g : I → Sec M U}

theorem lift_mod (hg : Generates (D.graded M) (fun j => D.q M U (g j)))
    (i : W ≤ U) (s : Sec M W) (hp : p ∈ W) :
    ∃ (T : Opens X) (k : T ≤ W), p ∈ T ∧ ∃ t ∈ spanAt M g (k.trans i),
      rst M k s - t ∈ D.raw M T := by
  obtain ⟨V,j,hv,a,ha⟩ := hg.expand i (D.q M W s) p hp
  obtain ⟨Y,l,hy,b,hb⟩ := D.lift_coeff a hv
  let v := ∑ r, b r • rst M ((l.trans j).trans i) (g r)
  have hm : v ∈ spanAt M g ((l.trans j).trans i) :=
    (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨b,rfl⟩
  have he : D.q M Y (rst M (l.trans j) s - v) = 0 := by
    rw [map_sub,sub_eq_zero,D.q_res]
    have hh := congrArg (rst (D.graded M) l) ha
    unfold v
    rw [rst_sum,rst_rst] at hh
    simpa only [D.q_sum,hb,rst_smul,rst_rst] using hh.symm
  obtain ⟨T,k,ht,hh⟩ := D.reduce_zero _ he p hy
  refine ⟨T,k.trans (l.trans j),ht,rst M k v,span_cut hm k,?_⟩
  have hsub (s t : Sec M Y) : rst M k (s-t) = rst M k s - rst M k t := map_sub _ _ _
  simpa only [hsub,rst_rst] using hh

theorem generate_aux (hg : Generates (D.graded M) (fun j => D.q M U (g j)))
    {n : ℕ} (i : W ≤ U) {a : Coeff R W} (h : Kills D.π n a) (s : Sec M W)
    (x : X) (hx : x ∈ W) : a • s ∈ nearSpan M g i x hx := by
  induction n generalizing W with
  | zero =>
    change a = 0 at h
    rw [h,zero_smul]
    exact Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨T,k,ht,t,hm,he⟩ := D.lift_mod hg i s hx
    have sub : ∀ v ∈ D.raw M T, ρ R k a • v ∈ nearSpan M g (k.trans i) x ht := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem _ hb =>
        obtain ⟨b,hb,y,rfl⟩ := hb
        rw [← mul_smul]
        exact ih (k.trans i) (h T k b hb) y ht
      | zero => rw [smul_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ h1 h2 => rw [smul_add]; exact Submodule.add_mem _ h1 h2
      | smul c v _ h' =>
        rw [← mul_smul,D.comm _ c,mul_smul]
        exact Submodule.smul_mem _ _ h'
    apply nearSpan_of_cut (ht := ht) (k := k)
    rw [rst_smul]
    have hh := sub _ he
    rw [smul_sub] at hh
    have ht' : t ∈ nearSpan M g (k.trans i) x ht :=
      ⟨_,le_rfl,ht,by rw [rst_id]; exact hm⟩
    exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ (ρ R k a) ht')).mp hh

theorem generate (hg : Generates (D.graded M) (fun j => D.q M U (g j))) :
    Generates M g := by
  intro W i s x hx
  obtain ⟨Y,hy,n,hn⟩ := D.nil x
  let k : W ⊓ Y ≤ W := inf_le_left
  have h := D.kills_res hn (inf_le_right (a := W))
  rw [map_one] at h
  have hv := D.generate_aux hg (k.trans i) h (rst M k s) x ⟨hx,hy⟩
  rw [one_smul] at hv
  exact nearSpan_of_cut hv

end Oka.Stein.Thickening
