module

public import ANNS.ChapterIII.InitialResolutionSum

/-! # ANNS III.2.71–72. Detecting isolation by containing a power at every point of a fiber -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification IdentityGluing
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
variable {I : DefiningIdeal R}
open LocalEquation
open Reduction
variable {α : Type} {F : Finset α} {P : α → Set R.space} {r : α → ℕ}
    {snc inv : Prop}
open OpenRestriction Separated
variable {x : R.space} {K : Set R.space}
open PointBlowup PointPrincipal
open IsLocalRing

theorem support_near (h : IsComplexSpace R) (hw : AnalyticSubset R W)
    (x : R.space) (a : (vanishing R W).atPoint x ^ m ≤ I.atPoint x) :
    ∀ᶠ y in 𝓝 x, y ∈ I.support → y ∈ W := by
  have hs : setGerm R x I.support ≤ setGerm R x W := by
    rw [← Branches.zero_germ_inverse h (Branches.analytic_germ hw x),Branches.le_zero]
    intro z hz
    exact vanishing_radical R I.support x ⟨m,supported I x
      (a (Ideal.pow_mem_pow hz m))⟩
  exact Filter.Germ.coe_le.mp hs

theorem isolate_of_eventually {Y : Type} [TopologicalSpace Y] {p : Y} {B : Set Y}
    (hp : p ∈ B) (a : ∀ᶠ y in 𝓝 p, y ∈ B → y = p) :
    ∃ U, IsOpen U ∧ U ∩ B = {p} := by
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp a
  exact ⟨U,ho,subset_antisymm (fun _ hy => hu hy.1 hy.2) (singleton_subset_iff.mpr ⟨hx,hp⟩)⟩

theorem isolate_of_fiber {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : Y} {B : Set Y} (hp : p ∈ B) {f : X → Y} (hs : Function.Surjective f)
    (hc : IsClosedMap f) (a : ∀ x, f x = p → ∀ᶠ y in 𝓝 x, f y ∈ B → f y = p) :
    ∃ U, IsOpen U ∧ U ∩ B = {p} := by
  let C := f ⁻¹' (B \ {p})
  have hn : p ∉ f '' closure C := by
    rintro ⟨x,hx,e⟩
    obtain ⟨y,hy,hz⟩ := (mem_closure_iff_nhds.mp hx) _ (a x e)
    exact hz.2 (hy hz.1)
  apply isolate_of_eventually hp
  filter_upwards [(hc _ isClosed_closure).isOpen_compl.eventually_mem hn] with y hy
  intro h
  by_contra ne
  obtain ⟨x,rfl⟩ := hs y
  exact hy ⟨x,subset_closure (show x ∈ C from ⟨h,ne⟩),rfl⟩

theorem reduction_isolated (h : IsComplexSpace R) (hx : x ∈ I.support)
    (a : ReducesPower (I.atPoint x) m) : ∃ U, IsOpen U ∧ U ∩ I.support = {x} := by
  obtain ⟨r,hr⟩ := a.2
  have k : (vanishing R {x}).atPoint x ^ (m+r) ≤ I.atPoint x := by
    rw [point_stalk]
    exact hr.trans Ideal.mul_le_left
  exact isolate_of_eventually hx (support_near h (one_analytic h x) x k)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
