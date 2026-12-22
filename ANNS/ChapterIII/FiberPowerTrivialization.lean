module

public import ANNS.ChapterIII.FiberNormalFrames

/-! # ANNS III.2.205. Unitary trivialization allowing empty members of the cover -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}

theorem constant_vertices (hc : ∀ i, IsPreconnected (U i : Set X))
    (v : OrderedCech.Comparison.A (GX X Torus) U 0) :
    ∃ u : I → Torus, v = vertices U u := by
  let s (i : I) := OrderedCech.point (GX X Torus).obj U v i le_rfl
  have e (i : I) : ∃ c : Torus, ∀ x : U i, (s i).val x = c := by
    have : PreconnectedSpace (U i) := isPreconnected_iff_preconnectedSpace.mp (hc i)
    rcases isEmpty_or_nonempty (U i) with h|h
    · exact ⟨0,fun y => (h.false y).elim⟩
    obtain ⟨x⟩ := h
    exact ⟨(s i).val x,fun y => IsLocallyConstant.apply_eq_of_preconnectedSpace
      (f := (s i).val) (s i).property y x⟩
  choose u k using e
  refine ⟨u,?_⟩
  funext t
  obtain ⟨i,rfl⟩ : ∃ i, t = fun _ => i := ⟨t 0,by funext j; fin_cases j; rfl⟩
  exact Subtype.ext (funext fun x => k i ⟨x.val,x.property 0⟩)

theorem preconnected_normalize (hu : iSup U = ⊤) (hc : ∀ i, IsPreconnected (U i : Set X))
    (ha : Closed a) {m : ℕ} (hm : 0 < m) (e : m • classOf hu a ha = 0) :
    ∃ u : I → Torus, Normalized (adjust a u) m := by
  have h := closed_power ha (m:ℤ)
  have d : cl ((m:ℤ) • a) h = 0 := by
    apply degree_one_inj _ hu
    rw [map_zero]
    exact (class_power hu ha (m:ℤ)).trans ((Nat.cast_smul_eq_nsmul ℤ _ _).trans e)
  obtain ⟨v,hv⟩ := (cl_zero_iff _ h).mp d
  obtain ⟨u,rfl⟩ := constant_vertices hc v
  have k : vertices U (-u) = -vertices U u := rfl
  have g : adjust ((m:ℤ) • a) (-u) = 0 := by rw [adjust,k,map_neg,hv,add_neg_cancel]
  obtain ⟨b,_,hb⟩ := normalize_from hm (-u) g
  exact ⟨b,hb⟩

end ANNS.ChapterIII.FiberExpansion

