module

public import Oka.GrauertRows

/-! A finite presentation of a cohomology sheaf in one degree. A section is
locally represented by a solution of a finite linear system. Relations
between representatives are given by the columns of the preceding matrix. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}


open Stein.Thickening

variable [Fintype I]

/-- The two matrices can both have nonzero rank. Lifts and boundaries need
only exist locally, as required for sheaf cohomology. -/
structure Window (M : SheafOfModules.{0} R) (U : Opens Y) where
  I : Type
  J : Type
  L : Type
  fI : Fintype I
  fJ : Fintype J
  fL : Fintype L
  out : I → Row R J U
  prev : L → Row R I U
  repr : ∀ {V : Opens Y} (i : V ≤ U) (a : Row R I V),
    @mix _ _ R _ _ _ _ fI out i a = 0 → Sec M V
  onto : ∀ {V : Opens Y} (i : V ≤ U) (s : Sec M V) (p : Y), p ∈ V →
    ∃ (W : Opens Y) (k : W ≤ V), p ∈ W ∧ ∃ a h, repr (k.trans i) a h = rst M k s
  cut_repr : ∀ {V W : Opens Y} (i : V ≤ U) (k : W ≤ V) a h,
    ∃ h', repr (k.trans i) (cut k a) h' = rst M k (repr i a h)
  linear : ∀ {V W : Opens Y} {K : Type} [Fintype K] (i : V ≤ U)
      (g : K → Row R I V) (hg : ∀ l, @mix _ _ R _ _ _ _ fI out i (g l) = 0)
      (k : W ≤ V) (a : Row R K W),
    ∃ h, repr (k.trans i) (mix g k a) h =
      ∑ l, a l • rst M k (repr i (g l) (hg l))
  exact : ∀ {V : Opens Y} (i : V ≤ U) a h, repr i a h = 0 ↔
    ∀ x ∈ V, ∃ (W : Opens Y) (k : W ≤ V), x ∈ W ∧
      ∃ b, cut k a = @mix _ _ R _ _ _ _ fL prev (k.trans i) b

namespace Window
variable (B : Window M U)

instance : Fintype B.I := B.fI
instance : Fintype B.J := B.fJ
instance : Fintype B.L := B.fL

include B in
theorem local_generators (hr : Coherent R (SheafOfModules.unit R)) (hp : p ∈ U) :
    ∃ (V : Opens Y), p ∈ V ∧ ∃ (I : Type) (_ : Fintype I) (g : I → Sec M V), Generates M g := by
  obtain ⟨V,i,hv,J,fJ,G,hG,gen⟩ := syzygies hr B.out hp
  refine ⟨V,hv,J,fJ,fun j => B.repr i (G j) (hG j),?_⟩
  intro W k s x hx
  obtain ⟨T,l,ht,a,ha,he⟩ := B.onto (k.trans i) s x hx
  obtain ⟨D,r,hd,b,hb⟩ := gen T (l.trans k) a ha x ht
  obtain ⟨h',h₁⟩ := B.linear i G hG (r.trans (l.trans k)) b
  obtain ⟨_,h₂⟩ := B.cut_repr ((l.trans k).trans i) r a ha
  have eq : mix G (r.trans (l.trans k)) b = cut r a := funext hb
  refine ⟨D,r.trans l,hd,(Submodule.mem_span_range_iff_exists_fun _).mpr ⟨b,?_⟩⟩
  rw [← h₁]
  have aux : ∀ b' (hb' : mix B.out ((r.trans (l.trans k)).trans i) b' = 0),
      b' = cut r a → B.repr _ b' hb' = rst M (r.trans l) s := by
    intro b' hb' e
    subst b'
    rw [h₂,he,rst_rst]
  exact aux _ _ eq

theorem lift_many (i : V ≤ U) (s : K → Sec M V) [Fintype K] (hp : p ∈ V) :
    ∃ (W : Opens Y) (k : W ≤ V), p ∈ W ∧ ∃ (a : K → Row R B.I W)
      (ha : ∀ t, mix B.out (k.trans i) (a t) = 0),
      ∀ t, B.repr (k.trans i) (a t) (ha t) = rst M k (s t) := by
  choose T j ht a h he using fun t => B.onto i (s t) p hp
  obtain ⟨W,k,hw,l⟩ := refine_all hp ht
  choose h' he' using fun t => B.cut_repr ((j t).trans i) (l t) (a t) (h t)
  refine ⟨W,k,hw,fun t => cut (l t) (a t),h',fun t => ?_⟩
  rw [he',he,rst_rst]


include B in
theorem relations (hr : Coherent R (SheafOfModules.unit R))
    (s : I → Sec M V) (hU : p ∈ U) (hp : p ∈ V) :
    Solved R V p I (fun i => Equation M s i) := by
  let A := V ⊓ U
  let u : A ≤ U := inf_le_right
  let v : A ≤ V := inf_le_left
  obtain ⟨W,k,hw,g,hg,he⟩ := B.lift_many u (fun l => rst M v (s l)) ⟨hp,hU⟩
  let f (j : B.L) := cut (k.trans u) (B.prev j)
  have em {T : Opens Y} (i : T ≤ W) (b : Row R B.L T) :
      mix f i b = mix B.prev (i.trans (k.trans u)) b := by
    funext x
    simp only [mix,f,cut,Transfer.rr]
  have eq {T : Opens Y} (i : T ≤ W) (a : Row R I T) :
      Equation M s (i.trans (k.trans v)) a ↔
        ∀ x ∈ T, ∃ (Q : Opens Y) (j : Q ≤ T), x ∈ Q ∧
          ∃ b, mix g (j.trans i) (cut j a) = mix f (j.trans i) b := by
    obtain ⟨d,hd⟩ := B.linear (k.trans u) g hg i a
    simp only [he,rst_rst] at hd
    unfold Equation
    rw [← hd,B.exact]
    simp only [em,mix_cut]
  obtain ⟨T,i,ht,D,fD,G,hG,gen⟩ := eliminate_rows hr g f hw
  refine ⟨T,i.trans (k.trans v),ht,D,fD,G,?_,?_⟩
  · intro j
    apply (eq i _).mpr
    intro x hx
    exact ⟨_,le_rfl,hx,by rw [cut_id]; exact hG j⟩
  · intro P l a ha x hx
    obtain ⟨Q,j,hq,b,hb⟩ := (eq (l.trans i) a).mp ha x hx
    obtain ⟨D',r,hd,c,hc⟩ := gen Q (j.trans l) (cut j a) ⟨b,hb⟩ x hq
    exact ⟨D',r.trans j,hd,c,fun t => (hc t).trans (Transfer.rr _ _ _)⟩

end Window

theorem coherent_of_windows (hr : Coherent R (SheafOfModules.unit R))
    (h : ∀ p : Y, ∃ U : Opens Y, p ∈ U ∧ Nonempty (Window M U)) : Coherent R M := by
  constructor
  · apply finite_of
    intro p
    obtain ⟨U,hp,⟨B⟩⟩ := h p
    exact B.local_generators hr hp
  · intro U n φ
    apply kernel_of_solved
    intro p hp
    obtain ⟨V,hv,⟨B⟩⟩ := h p
    exact B.relations hr _ hv hp


end Oka.Grauert
