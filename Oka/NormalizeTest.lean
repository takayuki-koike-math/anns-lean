module

public import Oka.NormalizeHol
public import Oka.AnalyticRingStalk

/-! Stalk equality by testing sections on a distinguished locus. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {E : Set X}
variable {R : Type} [Ring R] {l : Filter V}

/-- A sheaf whose sections can be tested by their values on E.
A total representative is fixed, with irrelevant values off its domain. -/
structure Test (S : TopCat.Sheaf RingCat.{0} (TopCat.of X)) (E : Set X) where
  fn : ∀ U : Opens X, Coeff S U → X → ℂ
  ev : ∀ {U : Opens X}, U → Coeff S U →+* ℂ
  app : ∀ {U : Opens X} (s : Coeff S U) (x : U), fn U s x = ev x s
  res : ∀ {U D : Opens X} (i : D ≤ U) (s : Coeff S U) (x : X), x ∈ D →
    fn D (ρ S i s) x = fn U s x
  ext : ∀ {U : Opens X} {s t : Coeff S U}, (∀ x ∈ U, x ∈ E → fn U s x = fn U t x) → s = t

theorem Test.shrink (d : Test S E) (h : p ∈ U) {s t : Coeff S U}
    (e : d.fn U s =ᶠ[𝓝[E] p] d.fn U t) :
    ∃ (D : Opens X) (_ : p ∈ D) (i : D ≤ U), ρ S i s = ρ S i t := by
  obtain ⟨W,hw,ho,hp⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp e)
  let D : Opens X := U ⊓ ⟨W,ho⟩
  refine ⟨D,⟨h,hp⟩,inf_le_left,d.ext ?_⟩
  intro x hx he
  rw [d.res _ _ _ hx,d.res _ _ _ hx]
  exact hw hx.2 he

theorem Test.eq (d : Test S E) (h : p ∈ U) (k : p ∈ D) {s : Coeff S U} {t : Coeff S D} :
    germ S h s = germ S k t ↔ d.fn U s =ᶠ[𝓝[E] p] d.fn D t := by
  constructor
  · intro e
    obtain ⟨W,hw,i,j,he⟩ := StalkRing.common e
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [W.isOpen.eventually_mem hw] with x hx _
    rw [← d.res i _ _ hx,← d.res j _ _ hx,he]
  intro e
  let W := U ⊓ D
  have hw : p ∈ W := ⟨h,k⟩
  have i : W ≤ U := inf_le_left
  have j : W ≤ D := inf_le_right
  obtain ⟨L,hl,r,er⟩ := d.shrink hw (s := ρ S i s) (t := ρ S j t) (by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [W.isOpen.eventually_mem hw,eventually_nhdsWithin_iff.mp e] with x hx he h'
    rw [d.res _ _ _ hx,d.res _ _ _ hx,he h'])
  have eq := congrArg (germ S hl) er
  rwa [StalkRing.restrict,StalkRing.restrict,StalkRing.restrict,StalkRing.restrict] at eq
end Oka.Grauert.Normalize
