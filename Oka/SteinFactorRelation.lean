module

public import Oka.SteinFactorSpace

/-! The quotient relation and properness of the connected-fibre projection. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f) (hf : IsProperMap f)


omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem on_univ (h : IsProperMap f) :
    IsProperMap (fun x : (univ : Set X) => f x.val) :=
  h.comp isClosed_univ.isClosedEmbedding_subtypeVal.isProperMap

include a b g hf

theorem related (x y : X) : point f x = point f y ↔ (x,y) ∈ pairs A f univ := by
  have e (h : f x = f y) : point f x = point f y ↔ Agree A f univ x y := by
    let u : points univ f (f x) := ⟨x,trivial,rfl⟩
    let v : points univ f (f x) := ⟨y,trivial,h.symm⟩
    have H : point f u.val = point f v.val ↔ ConnectedComponents.mk u = ConnectedComponents.mk v := by
      rw [← sheet_mk,← sheet_mk]
      exact (sheet_injective f (f x)).eq_iff
    exact H.trans (connected_iff a b g (analytic_univ A) (on_univ hf) u v)
  exact ⟨fun h => ⟨⟨⟨trivial,trivial⟩,congrArg out h⟩,(e (congrArg out h)).mp h⟩,
    fun h => (e h.1.2).mpr h.2⟩

theorem closed_point : IsClosedMap (point f) := by
  intro K hk
  apply (quotient f).isCoinducing.isClosed_preimage.mp
  let L := pairs A f univ ∩ Prod.snd ⁻¹' K
  have hc : IsClosed L := (FibrePairs.analytic a b g (analytic_univ A) (on_univ hf)).closed.inter
    (hk.preimage continuous_snd)
  have hp := proper_first (f := f) (on_univ hf) hc fun _ h => h.1.1
  have e : point f ⁻¹' (point f '' K) = (fun z : L => z.val.1) '' univ := by
    ext x
    constructor
    · rintro ⟨y,hy,ey⟩
      exact ⟨⟨(x,y),(related a b g hf x y).mp ey.symm,hy⟩,trivial,rfl⟩
    · rintro ⟨⟨z,he,hy⟩,_,rfl⟩
      exact ⟨z.2,hy,((related a b g hf _ _).mpr he).symm⟩
  rw [e]
  exact hp.isClosedMap _ isClosed_univ

theorem proper_point : IsProperMap (π f) := by
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨(π f).hom.continuous,closed_point a b g hf,fun z => ?_⟩
  change IsCompact (Fiber (π f) z)
  rw [fibre_point]
  have : CompactSpace (points univ f z.1) :=
    isCompact_iff_compactSpace.mp (FibrePairs.compact (f := f) (on_univ hf)
      (isCompact_singleton (x := z.1)))
  exact isClosed_connectedComponent.isCompact.image continuous_subtypeVal

theorem hausdorff : T2Space (Middle f) := by
  have hp := proper_point a b g hf
  apply t2_iff_isClosed_diagonal.mpr
  have e : diagonal (Middle f) = Prod.map (point f) (point f) '' diagonal X := by
    ext z
    constructor
    · intro h
      exact ⟨(select z.1,select z.1),rfl,Prod.ext (point_select _) ((point_select _).trans h)⟩
    · rintro ⟨⟨x,y⟩,h,rfl⟩
      exact congrArg (point f) h
  rw [e]
  exact (hp.prodMap hp).isClosedMap _ isClosed_diagonal
end Oka.Grauert.SteinFactor
