module

public import Oka.FibreIsolatedNeighbourhood
public import Oka.LocalGeneration

/-! Over the isolated part of a supported fibre, each germ is represented on the inverse image of a base neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs Thickening
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {x y : X} {Z K L : Set X} {E : Set Y} {V W : Opens Y} {U P Q : Opens X}
variable {I : Type} [Fintype I]
variable (hf : ProperSupport f M)

theorem by_zero (s : Sec M U) (d : Disjoint (U : Set X) (P : Set X)) :
    ∃ t : Sec M (U ⊔ P), rst M le_sup_left t = s ∧ rst M le_sup_right t = 0 :=
  glue_two (U := U) (W := P) (under M) s 0
    (empty_eq M (D := U ⊓ P) (fun _ h => disjoint_left.mp d h.1 h.2) _ _)

theorem agreement (s : Sec M U) (hs : Carries M P U) :
    ∃ t : Sec M P, rst M (inf_le_left (b := U)) t = rst M inf_le_right s :=
  hs.restrict.sec_onto inf_le_left (rst M inf_le_right s)

variable {p : Y}

theorem off_rest (h : Disjoint K (exceptional f Z)) (i : K ⊆ Fiber f p) :
    Disjoint K (closure ((Z ∩ Fiber f p) \ K)) := by
  refine disjoint_left.mpr fun x hx he => disjoint_left.mp h hx ?_
  change x ∈ closure ((Z ∩ Fiber f (f x)) \ {x})
  rw [show f x = p from i hx]
  exact closure_mono (sdiff_subset_sdiff Subset.rfl (singleton_subset_iff.mpr hx)) he

include hf in
theorem near_set [NormalSpace X] [T1Space X]
    (hk : IsClosed K) (i : K ⊆ Fiber f p) (h : Disjoint K (exceptional f (moduleSupport M)))
    (s : Sec M U) (hu : K ⊆ U) :
    ∃ (V : Opens Y) (_ : p ∈ V) (P : Opens X) (_ : K ⊆ P) (j : P ≤ U)
      (k : P ≤ pre f V) (t : Sec M (pre f V)), rst M k t = rst M j s := by
  obtain ⟨P,Q,hp,hq,l,m,d⟩ := normal_separation hk isClosed_closure (off_rest h i)
  let L : Opens X := ⟨P,hp⟩ ⊓ U
  let W : Opens X := ⟨Q,hq⟩
  have l' : K ⊆ L := fun _ hx => ⟨l hx,hu hx⟩
  have j : L ≤ U := inf_le_right
  obtain ⟨w,hw,_⟩ := by_zero (rst M j s)
    (show Disjoint (L : Set X) (W : Set X) from d.mono_left (fun _ b => b.1))
  have c : ∀ y ∈ moduleSupport M, f y = p → y ∈ L ⊔ W := by
    intro y hy he
    by_cases r : y ∈ K
    · exact Or.inl (l' r)
    · exact Or.inr (m (subset_closure ⟨⟨hy,he⟩,r⟩))
  obtain ⟨V,hv,hc⟩ := hf.neighbourhood _ c
  obtain ⟨t,ht⟩ := agreement w hc
  let B := pre f V ⊓ L
  have k : B ≤ pre f V ⊓ (L ⊔ W) :=
    le_inf inf_le_left (inf_le_right.trans le_sup_left)
  refine ⟨V,hv,B,fun x hx => ⟨?_,l' hx⟩,inf_le_right.trans j,inf_le_left,t,?_⟩
  · change f x ∈ V
    rwa [show f x = p from i hx]
  · have he := congrArg (rst M k) ht
    have he' := congrArg (rst M (show B ≤ L from inf_le_right)) hw
    simp only [rst_rst] at he he'
    exact he.trans he'

variable [T1Space X] [NormalSpace X]

include hf in
theorem extend (hx : x ∉ exceptional f (moduleSupport M))
    (hxu : x ∈ U) (s : Sec M U) :
    ∃ (V : Opens Y) (_ : f x ∈ V) (P : Opens X) (_ : x ∈ P) (i : P ≤ U)
      (j : P ≤ pre f V) (t : Sec M (pre f V)), rst M j t = rst M i s := by
  obtain ⟨V,hv,P,hp,i,j,t,e⟩ := near_set hf (p := f x) isClosed_singleton
    (singleton_subset_iff.mpr rfl) (disjoint_singleton_left.mpr hx) s
    (singleton_subset_iff.mpr hxu)
  exact ⟨V,hv,P,hp rfl,i,j,t,e⟩
end Oka.Grauert.Generation
