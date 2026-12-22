module

public import ANNS.ChapterIII.UedaSmallTransition
public import ANNS.ChapterII.CompactTupleRefinement

/-! # ANNS III.2.204. A single finite refinement for every locally constant cocycle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1820000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Cech

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {U : I → Opens X} {V : J → Opens X}

/-- Each double intersection of the refinement lies in one preconnected piece of
the original double intersection. No bound on the number of components is assumed. -/
def Samples (r : OrderedCech.Refinement U V) : Prop :=
  ∀ t : Fin 2 → J, ∃ P : Opens X, meet V t ≤ P ∧ P ≤ meet U (r.index ∘ t) ∧
    IsPreconnected (P : Set X)

theorem finite_sampling [CompactSpace X] [T2Space X] (D : ComplexGeometry.Atlas X)
    (hu : iSup U = ⊤) :
    ∃ (J : Type) (_ : Finite J) (V : J → Opens X) (_ : iSup V = ⊤)
      (r : OrderedCech.Refinement U V), Samples r := by
  let L (t : Fin 2 → I) := {P : Opens X // P ≤ meet U t ∧ IsPreconnected (P : Set X)}
  have nz (t : Fin 2 → I) : Nonempty (L t) := ⟨⟨⊥,bot_le,isPreconnected_empty⟩⟩
  let W (t : Fin 2 → I) (i : L t) : Opens X := i.val
  have hW (t : Fin 2 → I) : meet U t ≤ ⨆ i, W t i := by
    intro x hx
    obtain ⟨P,hp,k,l,_⟩ := small_window D hx
    exact Opens.mem_iSup.mpr ⟨⟨P,k,l.2⟩,hp⟩
  obtain ⟨J,f,V,hv,r,_,e⟩ := lemma_3_116 (n := 1) (Λ := L) hu W hW
  refine ⟨J,f,V,hv,r,fun t => ?_⟩
  obtain ⟨i,hi⟩ := e t
  exact ⟨_,hi,i.property.1,i.property.2⟩

theorem Samples.constant {r : OrderedCech.Refinement U V} (s : Samples r)
    (a : Edges U G) (t : Fin 2 → J) (x y : meet V t) :
    (pull (GX X G).obj r 1 a t).val x = (pull (GX X G).obj r 1 a t).val y := by
  obtain ⟨P,hp,le,conn⟩ := s t
  have : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp conn
  let v := res (GX X G).obj le (a (r.index ∘ t))
  exact IsLocallyConstant.apply_eq_of_preconnectedSpace (f := v.val) v.property
    ⟨x.val,hp x.property⟩ ⟨y.val,hp y.property⟩

abbrev ArrayOf (I : Type) := (Fin 2 → I) → ℝ

def constantEdges (U : I → Opens X) (z : ArrayOf I) : Edges U ℝ :=
  fun t => ⟨fun _ => z t,IsLocallyConstant.const _⟩

theorem Samples.read [Fintype J] {r : OrderedCech.Refinement U V} (s : Samples r)
    {a : Edges U ℝ} {B : ℝ} (hb : 0 ≤ B) (h : Small a B) :
    ∃ z : ArrayOf J, constantEdges V z = pull (GX X ℝ).obj r 1 a ∧ ‖z‖ ≤ B := by
  have hv (t : Fin 2 → J) : ∃ v : ℝ, (∀ x : meet V t, v = (pull (GX X ℝ).obj r 1 a t).val x) ∧
      ‖v‖ ≤ B := by
    by_cases he : Nonempty (meet V t)
    · obtain ⟨x⟩ := he
      refine ⟨_,s.constant a t x,?_⟩
      let y : meet U (r.index ∘ t) := ⟨x.val,refine_le r t x.property⟩
      change ‖(a (r.index ∘ t)).val y‖ ≤ B
      rw [Real.norm_eq_abs,← Transition.value_eq a (r.index ∘ t) y]
      exact h _ _ _ (y.property 0) (y.property 1)
    exact ⟨0,fun x => (he ⟨x⟩).elim,by simpa using hb⟩
  choose z hz hn using hv
  exact ⟨z,funext fun t => Subtype.ext (funext (hz t)),(pi_norm_le_iff_of_nonneg hb).mpr hn⟩

end ANNS.ChapterIII.UedaEstimate.Cech
