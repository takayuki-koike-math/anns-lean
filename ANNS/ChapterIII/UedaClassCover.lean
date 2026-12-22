module

public import ANNS.ChapterIII.UedaFiniteSampling
public import ANNS.ChapterIII.AtlasContractible
public import ANNS.ChapterII.GoodDegreeComparison

/-! # ANNS III.2.204. One cover representing all locally constant first cohomology classes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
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

theorem trivializing_cover (A : ComplexGeometry.Atlas X) :
    ∃ U : X → Opens X, iSup U = ⊤ ∧ DegreeOne.Trivializing U := by
  let := A.contractible_windows
  have h (x : X) : ∃ V : Opens X, x ∈ V ∧
      (⟨Subtype.val,continuous_subtypeVal⟩ : C(↥V,X)).Nullhomotopic := by
    obtain ⟨S,⟨hs,hc⟩,_⟩ := (contractible_basis x).mem_iff.mp Filter.univ_mem
    obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp hs
    refine ⟨⟨W,ho⟩,hx,?_⟩
    exact ((id_nullhomotopic S).comp_right
      (⟨Subtype.val,continuous_subtypeVal⟩ : C(↥S,X))).comp_left (ContinuousMap.inclusion hw)
  choose U hu hn using h
  exact ⟨U,top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,hu x⟩,fun i _ => hn i⟩

abbrev marks (U : I → Opens X) (z : (Fin 2 → I) → G) : Edges U G :=
  fun t => ⟨fun _ => z t,IsLocallyConstant.const _⟩

theorem marks_value (U : I → Opens X) (z : (Fin 2 → I) → G) {i j : I}
    {x : X} (hi : x ∈ U i) (hj : x ∈ U j) : Transition.value (marks U z) i j x = z ![i,j] := by
  have h : x ∈ meet U ![i,j] := by
    intro k
    fin_cases k
    · exact hi
    exact hj
  exact dite_eq_left h

/-- A single value for each ordered pair, including on disconnected intersections. -/
def Represents (hv : iSup V = ⊤) : Prop :=
  ∀ (G : Type) [AddCommGroup G] (x : Class X G),
    ∃ (z : (Fin 2 → J) → G) (h : Closed (marks V z)), classOf hv _ h = x

theorem Samples.represents {r : OrderedCech.Refinement U V} (s : Samples r)
    (hu : iSup U = ⊤) (hv : iSup V = ⊤) (tr : DegreeOne.Trivializing U) :
    Represents hv := by
  intro G _ x
  obtain ⟨w,rfl⟩ := (kappa_one_bijective hu tr G).2 x
  obtain ⟨a,ha,rfl⟩ := cl_surj w
  have hc (t : Fin 2 → J) : ∃ c : G, ∀ y : meet V t, c = (pull (GX X G).obj r 1 a t).val y := by
    by_cases h : Nonempty (meet V t)
    · obtain ⟨p⟩ := h
      exact ⟨_,s.constant a t p⟩
    exact ⟨0,fun y => (h ⟨y⟩).elim⟩
  choose z hz using hc
  have e : marks V z = pull (GX X G).obj r 1 a := funext fun t => Subtype.ext (funext (hz t))
  have k : Closed (marks V z) := by rw [e]; exact refine_closed r ha
  refine ⟨z,k,?_⟩
  exact (congrArg (kappa (GX X G) 1 hv)
    (cl_eq_mk _ _ _ _ e)).trans (refine_class r hu hv a ha)

theorem class_cover [CompactSpace X] [T2Space X] (A : ComplexGeometry.Atlas X) :
    ∃ (J : Type) (_ : Fintype J) (V : J → Opens X) (hv : iSup V = ⊤),
      (∀ j, IsConnected (V j : Set X)) ∧ Represents hv := by
  obtain ⟨U,hu,tr⟩ := trivializing_cover A
  obtain ⟨I,_,W,hw,r,s⟩ := finite_sampling A hu
  obtain ⟨Q⟩ := refinement A W (fun x => Opens.mem_iSup.mp (by rw [hw]; trivial))
  let q : OrderedCech.Refinement U Q.patch :=
    ⟨r.index ∘ Q.tag,fun i => (Q.inside i).trans (r.le _)⟩
  have k : Samples q := by
    intro t
    obtain ⟨P,hp,he,conn⟩ := s (Q.tag ∘ t)
    exact ⟨P,(refine_le (coverRefinement Q) t).trans hp,he,conn⟩
  exact ⟨Q.Index,Q.finite,Q.patch,cover_total Q,Q.connected,k.represents hu _ tr⟩

end ANNS.ChapterIII.UedaEstimate.Cech
