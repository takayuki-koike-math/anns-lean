module

public import ANNSUedaBridge.Koike410Divisor
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # ANNS V.4.10. The affine locus and one extra point over each point of the base -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

variable (D : Presentation B J L)

/-- The graph of the projection with one point over each x adjoined at infinity. -/
def graph : Set (X × OnePoint Y) :=
  {p | ∀ z : Y, p.2 = z → p.1 = D.π z}

abbrev Total := ↥(graph D)

def embed (y : Y) : Total D :=
  ⟨(D.π y,y),fun _ h => congrArg D.π (OnePoint.coe_injective h)⟩

def infinity (x : X) : Total D :=
  ⟨(x,OnePoint.infty),fun z h => (OnePoint.infty_ne_coe z h).elim⟩

abbrev base (p : Total D) : X := p.val.1
abbrev coord (p : Total D) : OnePoint Y := p.val.2

theorem graph_closed [T2Space X] : IsClosed (graph D) := by
  let g := Prod.map (id : X → X) (OnePoint.some : Y → OnePoint Y)
  let E : Set (X × Y) := {p | p.1 = D.π p.2}
  have h : IsClosed E := isClosed_eq continuous_fst (D.reg.continuous.comp continuous_snd)
  have e : (graph D)ᶜ = g '' Eᶜ := by
    ext p
    constructor
    · intro a
      change ¬ ∀ z : Y, p.2 = z → p.1 = D.π z at a
      push Not at a
      obtain ⟨z,hz,b⟩ := a
      exact ⟨(p.1,z),b,Prod.ext rfl hz.symm⟩
    · rintro ⟨⟨x,z⟩,b,rfl⟩ c
      exact b (c z rfl)
  rw [← isOpen_compl_iff,e]
  exact (IsOpenMap.id.prodMap OnePoint.isOpenMap_coe) _ h.isOpen_compl

theorem compact [T2Space X] [CompactSpace X] : CompactSpace (Total D) :=
  isCompact_iff_compactSpace.mp (graph_closed D).isCompact

theorem continuous_base : Continuous (base D) := continuous_subtypeVal.fst
theorem continuous_coord : Continuous (coord D) := continuous_subtypeVal.snd

theorem continuous_embed : Continuous (embed D) :=
  (D.reg.continuous.prodMk OnePoint.continuous_coe).subtype_mk _

theorem continuous_infinity : Continuous (infinity D) :=
  (continuous_id.prodMk continuous_const).subtype_mk _

theorem embedding : Topology.IsEmbedding (embed D) :=
  Topology.IsEmbedding.of_comp (continuous_embed D) (continuous_coord D)
    OnePoint.isOpenEmbedding_coe.toIsEmbedding

theorem infinity_embedding : Topology.IsEmbedding (infinity D) :=
  Topology.IsEmbedding.of_comp (continuous_infinity D) (continuous_base D)
    Topology.IsEmbedding.id

theorem dichotomy (p : Total D) : (∃ y, embed D y = p) ∨ infinity D (base D p) = p := by
  by_cases h : p.val.2 = OnePoint.infty
  · exact Or.inr (Subtype.ext (Prod.ext rfl h.symm))
  obtain ⟨z,e⟩ := OnePoint.ne_infty_iff_exists.mp h
  exact Or.inl ⟨z,Subtype.ext (Prod.ext (p.property z e.symm).symm e)⟩

theorem outside (x : X) : infinity D x ∉ range (embed D) := by
  rintro ⟨y,h⟩
  exact OnePoint.coe_ne_infty y (congrArg (coord D) h)

theorem complement : (range (embed D))ᶜ = range (infinity D) := by
  ext p
  constructor
  · intro a
    exact ⟨base D p,(dichotomy D p).resolve_left a⟩
  · rintro ⟨x,rfl⟩
    exact outside D x

theorem open_embedding : Topology.IsOpenEmbedding (embed D) := by
  refine ⟨embedding D,?_⟩
  have e : range (embed D) = coord D ⁻¹' range OnePoint.some := by
    ext p
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,rfl⟩
    · rintro ⟨y,b⟩
      exact ⟨y,Subtype.ext (Prod.ext (p.property y b.symm).symm b)⟩
  rw [e]
  exact OnePoint.isOpen_range_coe.preimage (continuous_coord D)

end Projective

end
end ANNS.ChapterV.Affine
