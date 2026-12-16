module

public import Oka.FibrePairProper
public import Oka.FibreTraceCharacters

/-! A relatively clopen partition of a compact fibre extends to a locally constant quotient section over a neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibrePairs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan Remmert Fibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Map A B f}
variable {Z E : Set X} {p : Y} {x y : X} {U W : Opens X} {V D : Opens Y}
variable {I : Type} [Fintype I]


theorem on_parts (A : Functions X) (Z : Set X) (h : Disjoint (U : Set X) (W : Set X)) :
    ∃ s : Sec (QuotientSheaf A Z) (U ⊔ W),
      (∀ x : U, ∀ hx : x.val ∈ Z, value (U := U ⊔ W) ⟨x.val,Or.inl x.property⟩ hx s = 1) ∧
      (∀ x : W, ∀ hx : x.val ∈ Z, value (U := U ⊔ W) ⟨x.val,Or.inr x.property⟩ hx s = 0) := by
  let F := QuotientSheaf A Z
  let t := action (quotientMap A Z) U (1 : Coeff A.R U)
  let v : Sec F W := 0
  obtain ⟨s,hs,he⟩ := glue_two (U := U) (W := W) (under F) t v
    (empty_eq F (D := U ⊓ W) (fun _ k => disjoint_left.mp h k.1 k.2) _ _)
  refine ⟨s,fun x hx => ?_,fun x hx => ?_⟩
  · have e : rst F le_sup_left s = t := hs
    rw [← value_res le_sup_left x hx s,e]
    exact (value_map x hx _).trans (map_one _)
  · have e : rst F le_sup_right s = v := he
    rw [← value_res le_sup_right x hx s,e]
    exact value_zero _ _

theorem extend (hz : IsClosed Z) (hf : IsProperMap (fun x : Z => f x.val))
    (H : ∀ x : points Z f p, x.val ∈ U) (s : Sec (QuotientSheaf A Z) U) :
    Occurs A (fun x : points Z f p => value ⟨x.val,H x⟩ x.property.1 s) := by
  have q : moduleSupport (QuotientSheaf A Z) = Z := (quotient_support A Z).trans hz.closure_eq
  obtain ⟨V,hv,c⟩ := (support_proper (f := f) A hz hf).neighbourhood (y := p) U
    (by rw [q]; exact fun x h e => H ⟨x,h,e⟩)
  let l : pre f V ⊓ U ≤ pre f V := inf_le_left
  let r : pre f V ⊓ U ≤ U := inf_le_right
  obtain ⟨t,e⟩ := c.restrict.sec_onto l (rst _ r s)
  refine ⟨V,hv,t,funext fun x => ?_⟩
  let y : ↥(pre f V ⊓ U) := ⟨x.val,(atPoint hv x).property,H x⟩
  exact (value_res l y x.property.1 t).symm.trans
    ((congrArg (value y x.property.1) e).trans (value_res r y x.property.1 s))

theorem indicator [NormalSpace X] [T1Space Y]
    (A : Functions X) (hz : IsClosed Z) (hf : IsProperMap (fun x : Z => f x.val))
    {E : Set (points Z f p)} (he : IsClopen E) :
    Occurs A (fun x : points Z f p => if x ∈ E then 1 else 0) := by
  have h : IsClosed (Z ∩ Fiber f p) :=
    hz.inter (isClosed_singleton.preimage f.hom.continuous)
  obtain ⟨U,W,ou,ow,hU,hW,d⟩ := normal_separation
    (h.isClosedEmbedding_subtypeVal.isClosedMap _ he.isClosed)
    (h.isClosedEmbedding_subtypeVal.isClosedMap _ he.isOpen.isClosed_compl)
    (Set.disjoint_image_of_injective Subtype.val_injective disjoint_compl_right)
  let P : Opens X := ⟨U,ou⟩
  let Q : Opens X := ⟨W,ow⟩
  have e (x : points Z f p) (hx : x ∈ E) : x.val ∈ P := hU ⟨x,hx,rfl⟩
  have k (x : points Z f p) (hx : x ∉ E) : x.val ∈ Q := hW ⟨x,hx,rfl⟩
  have cov (x : points Z f p) : x.val ∈ P ⊔ Q := (em (x ∈ E)).imp (e x) (k x)
  obtain ⟨s,hs,ht⟩ := on_parts (U := P) (W := Q) A Z d
  convert extend hz hf cov s using 1
  funext x
  split_ifs with hx
  · exact (hs ⟨x.val,e x hx⟩ x.property.1).symm
  · exact (ht ⟨x.val,k x hx⟩ x.property.1).symm

theorem connected_of_agree [T2Space X] [NormalSpace X] [T1Space Y]
    (hz : IsClosed Z) (hf : IsProperMap (fun x : Z => f x.val))
    (x y : points Z f p) (h : Agree A f Z x.val y.val) :
    ConnectedComponents.mk x = ConnectedComponents.mk y := by
  have : CompactSpace (points Z f p) := isCompact_iff_compactSpace.mp
    (compact (f := f) hf (isCompact_singleton (x := p)))
  rw [ConnectedComponents.coe_eq_coe',connectedComponent_eq_iInter_isClopen,mem_iInter]
  intro E
  have e := (agree_iff x y).mp h _ (indicator A hz hf E.property.1)
  by_contra hn
  rw [ite_eq_right hn,ite_eq_left E.property.2] at e
  exact zero_ne_one e
end Oka.Grauert.FibrePairs
