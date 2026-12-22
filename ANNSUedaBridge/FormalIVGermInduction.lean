module

public import ANNSUedaBridge.FormalIVGermModulo

/-! # ANNS IV.2.14. Uniform ideal membership from the prime case -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Frisch
variable {R : LocRingSpC} {K : Set R.space} {x y : R.space}
variable {U V W : Opens R.space} {m n : ℕ} {I : Type}

variable {D : Ideals R} {a : Family R}

/-- W is fixed, while a representative of f can have an arbitrarily small
domain around K intersected with W. The smaller V must be independent of f. -/
def UniformAt (K : Set R.space) (D : Ideals R) (x : R.space) : Prop :=
  ∀ W ∈ 𝓝 x, ∃ V ∈ 𝓝 x, ∀ f : Family R,
    (∀ y ∈ K, y ∈ W → Modulo D f y) → f x ∈ D x → ∀ y ∈ K, y ∈ V → f y ∈ D y

theorem uniform_top (d : FiniteNear D x) (e : D x = ⊤) : UniformAt K D x := by
  intro W _
  have t := d.member (regular_one x) (by rw [e]; exact Submodule.mem_top)
  refine ⟨_,t,fun f _ _ y _ hy => ?_⟩
  change (1 : LocalRing R y) ∈ D y at hy
  simpa only [mul_one] using Ideal.mul_mem_left (D y) (f y) hy

theorem uniform_step (d : FiniteNear D x) (r : Regular a x)
    (h : UniformAt K (enlarge D a) x) (g : UniformAt K (colon D a) x) (hx : x ∈ K) :
    UniformAt K D x := by
  intro W w
  obtain ⟨U,u,l⟩ := h W w
  have rg : {y : R.space | FiniteNear D y ∧ Regular a y} ∈ 𝓝 x :=
    d.eventually.and r.eventually
  let A := (W ∩ U) ∩ {y : R.space | FiniteNear D y ∧ Regular a y}
  have q : A ∈ 𝓝 x := inter_mem (inter_mem w u) rg
  obtain ⟨V,v,m⟩ := g A q
  refine ⟨V ∩ A,inter_mem v q,?_⟩
  intro f z e
  have j := l f (fun y hy sw => (z y hy sw).mono (fun _ => le_sup_left)) ((show D x ≤ enlarge D a x from le_sup_left) e)
  have gg (y : R.space) : ∃ t : LocalRing R y, f y ∈ enlarge D a y → f y - t * a y ∈ D y := by
    by_cases b : f y ∈ enlarge D a y
    · obtain ⟨t,ht⟩ := decompose b
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun p => (b p).elim⟩
  choose t ht using gg
  have localT (y) (hy : y ∈ K) (u' : y ∈ A) : Modulo (colon D a) t y := by
    obtain ⟨⟨b,c⟩,dy,ry⟩ := u'
    have p := z _ hy b
    have s := (p.mono (E := enlarge D a) (fun _ => le_sup_left)).member
      (dy.enlarge ry) (j y hy c)
    exact divide_local p dy ry t (s.mono ht)
  have ex : t x ∈ colon D a x := by
    have v' := ht x (j x hx (mem_of_mem_nhds u))
    rw [colon,mem_multiplyBack]
    simpa only [sub_sub_cancel] using (D x).sub_mem e v'
  intro y hy hv
  have s : t y * a y ∈ D y := m t localT ex y hy hv.1
  simpa only [sub_add_cancel] using
    (D y).add_mem (ht y (j y hy hv.2.1.2)) s

theorem enlarge_lt (D : Ideals R) (a : Family R) (u : a x ∉ D x) :
    D x < enlarge D a x :=
  lt_iff_le_not_ge.mpr ⟨le_sup_left,fun e =>
    u (e ((show Ideal.span {a x} ≤ enlarge D a x from le_sup_right)
      (Ideal.subset_span (mem_singleton _))))⟩

theorem colon_lt (D : Ideals R) (a : Family R) {b : LocalRing R x}
    (u : b ∉ D x) (e : a x * b ∈ D x) : D x < colon D a x := by
  refine lt_iff_le_not_ge.mpr ⟨(fun t ht => Ideal.mul_mem_right _ _ ht),?_⟩
  exact fun l => u (l ((mem_multiplyBack _ _ _).mpr (by rwa [mul_comm])))

theorem of_prime (h : IsComplexSpace R) (hx : x ∈ K)
    (prime : ∀ E : Ideals R, FiniteNear E x → (E x).IsPrime → UniformAt K E x)
    (d : FiniteNear D x) : UniformAt K D x := by
  let _ := h.noetherian x
  suffices ∀ I : Ideal (LocalRing R x),
      ∀ E : Ideals R, E x = I → FiniteNear E x → UniformAt K E x from this _ D rfl d
  intro I
  induction I using IsNoetherian.induction with
  | _ I ih =>
    intro E eq k
    subst I
    by_cases b : E x = ⊤
    · exact uniform_top k b
    by_cases p : (E x).IsPrime
    · exact prime E k p
    have t : ∃ a b : LocalRing R x, a*b ∈ E x ∧ a ∉ E x ∧ b ∉ E x := by
      by_contra! r
      exact p ⟨b,fun {a b} e => or_iff_not_imp_left.mpr (r a b e)⟩
    obtain ⟨c,z,e,u,v⟩ := t
    obtain ⟨a,g,rfl⟩ := realize c
    exact uniform_step k g (ih _ (enlarge_lt E a u) _ rfl (k.enlarge g))
      (ih _ (colon_lt E a v e) _ rfl (k.colon h g)) hx

end Frisch

end ANNS.ChapterIV.SteinLimit
