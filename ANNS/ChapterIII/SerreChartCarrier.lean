module

public import ANNS.ChapterIII.SerreDualCarrier
public import ANNS.ChapterIII.DolbeaultCutAction

/-! # ANNS III.2.132. The space of tests carried by a compact subset of an open set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 7900
set_option synthInstance.maxHeartbeats 310000
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set Function
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open scoped Topology Manifold ContDiff Classical CousinData.Vector Bundle
open Atlas Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
variable {P : Presentation A V r} (C : FormTopology.Cover P)
open Hodge Hodge.DisplayProbe Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise
variable [T2Space X] (L : CompactExhaustion X) {p q : ℕ}
    (a : P.Inside ⊤)
open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction
open Bidegree.Frame

/-- No support condition is imposed on the boundary of the open set by a mere
pointwise restriction. Here the whole support lies in a compact subset. -/
def carried (p q : ℕ) (U : Opens X) : Submodule ℂ (C.LF p q L) where
  carrier := {v | ∃ K : Compacts X, (K : Set X) ⊆ U ∧ C.into p q L v ∈ C.fixed p q K}
  zero_mem' := ⟨⊥,empty_subset _,by rw [map_zero]; exact Submodule.zero_mem _⟩
  add_mem' := by
    rintro v w ⟨K,hK,e⟩ ⟨M,hM,f⟩
    refine ⟨K ⊔ M,union_subset hK hM,?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (C.fixed_mono p q K _ subset_union_left e)
      (C.fixed_mono p q M _ subset_union_right f)
  smul_mem' := by
    rintro z v ⟨K,hK,e⟩
    exact ⟨K,hK,by rw [map_smul]; exact Submodule.smul_mem _ _ e⟩

theorem carried_mono {U V : Opens X} (h : U ≤ V) :
    carried C L p q U ≤ carried C L p q V := by
  rintro v ⟨K,hK,e⟩
  exact ⟨K,hK.trans h,e⟩

theorem carried_inf {U V : Opens X} {v : C.LF p q L}
    (h : v ∈ carried C L p q U) (g : v ∈ carried C L p q V) :
    v ∈ carried C L p q (U ⊓ V) := by
  obtain ⟨K,hK,e⟩ := h
  obtain ⟨M,hM,f⟩ := g
  let N : Compacts X := ⟨(K : Set X) ∩ M,K.isCompact.inter M.isCompact⟩
  refine ⟨N,inter_subset_inter hK hM,(C.fixed_iff p q N _).mpr ?_⟩
  intro c x hx hn i
  by_cases h : x ∈ (K : Set X)
  · exact (C.fixed_iff p q M _).mp f c x hx (fun k => hn ⟨h,k⟩) i
  exact (C.fixed_iff p q K _).mp e c x hx h i

theorem carried_outside {U : Opens X} {v : C.LF p q L} (h : v ∈ carried C L p q U)
    (c : P.Display) {x : X} (hx : x ∈ c.base) (hn : x ∉ U) (i : Fin r) :
    atLF C L p q c x i v = 0 := by
  obtain ⟨K,hK,e⟩ := h
  exact (C.fixed_iff p q K _).mp e c x hx (fun k => hn (hK k)) i

theorem insertion_mem_carried (p q : ℕ) (i : Fin r) (η : Tests a.val.domain) :
    testInsert C L a p q i η ∈ carried C L p q a.val.base :=
  testInsert_carried C L a i η p q

theorem coefficient_test (K : Compacts X) (hK : (K : Set X) ⊆ a.val.base)
    {v : C.LF p q L} (e : C.into p q L v ∈ C.fixed p q K)
    (i : Fin r) (J : Index p a.val.dim) (H' : Index q a.val.dim) :
    ∃ φ : Test a.val.domain, includeTest a.val.domain φ =
      readCoeff J H' ((readLF C L p q v).val a i) ∧ tsupport φ ⊆ a.val.e '' K := by
  let f := readCoeff J H' ((readLF C L p q v).val a i)
  have hf : ChartFunction a K f.val := by
    refine ⟨f.property.1,?_⟩
    intro z hz hn
    have hw := (C.fixed_iff p q K _).mp e a.val _ (a.val.from_domain hz) hn i
    change atLF C L p q a.val _ i v = 0 at hw
    rw [atLF_formula C L a _ (a.val.from_domain hz),a.val.e.right_inv hz.1] at hw
    unfold f
    rw [eval_read,hw,map_zero]
  have hs : tsupport (clip a f.val) ⊆ a.val.e '' K :=
    closure_minimal (fun _ h => Classical.byContradiction fun hn => h (hf.zero_out hn))
      (image_compact K.isCompact hK).isClosed
  refine ⟨⟨_,hf.contDiff K.isCompact hK,hf.compact K.isCompact hK,hs.trans (image_sub hK)⟩,?_,hs⟩
  exact scalar_ext fun _ hz => clip_in _ hz

end ANNS.ChapterIII.SupportDuality
