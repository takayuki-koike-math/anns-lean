module

public import ANNS.ChapterIII.CupConvexCover

/-! # An integral acyclic carrier in the charted chain complex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext


open ChartedSubdivision LocalChains

namespace SmallCarrier

abbrev delta (Y : SSet.{0}) (q : ℕ) : Chain Y (q+1) →ₗ[ℤ] Chain Y q :=
  ((integerComplex Y).d (q+1) q).hom

abbrev unitChain (Y : SSet.{0}) {q : ℕ} (s : Y _⦋q⦌) := SimplicialChains.generator Y s

theorem boundary_cycle (z : Chain Y (q+1)) : NoBoundary (delta Y q z) := by
  intro m h
  subst q
  exact congrArg (fun f : (integerComplex Y).X (m+2) ⟶ (integerComplex Y).X m =>
    f.hom z) ((integerComplex Y).d_comp_d _ _ _)

theorem map_boundary {W : Type} [AddCommGroup W] [Module ℤ W]
    (Z : Submodule ℤ W) (f : Chain Y q →ₗ[ℤ] W) (s : Y _⦋q+1⦌)
    (h : ∀ i, f (unitChain Y (Y.δ i s)) ∈ Z) :
    f (delta Y q (unitChain Y s)) ∈ Z := by
  rw [delta,unitChain,SimplicialChains.boundary_generator,map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_zsmul]
    exact Z.toAddSubgroup.zsmul_mem (h i) _

/-- Nested sets for a chain homotopy through the required degree. -/
structure Carrier (A : Atlas M) (Y : SSet.{0}) (p : ℕ) where
  K : ∀ q : ℕ, Y _⦋q⦌ → Set M
  face : ∀ q, q+1 ≤ p → ∀ (s : Y _⦋q+1⦌) i, K q (Y.δ i s) ⊆ K (q+1) s
  fill : ∀ q, q ≤ p → ∀ s, Vanish A (K q s) q

abbrev Maps (A : Atlas M) (Y : SSet.{0}) := ∀ q : ℕ, Chain Y q →ₗ[ℤ] C A q

structure Supported (K : Carrier A Y p) (f : Maps A Y) : Prop where
  mem : ∀ q, q ≤ p → ∀ s, f q (unitChain Y s) ∈ loc A (K.K q s) q
  comm : ∀ q, q+1 ≤ p → ∀ z, d q (f (q+1) z) = f q (delta Y q z)
  degree : ∀ s, aug A 0 (f 0 (unitChain Y s)) = 1

variable {K : Carrier A Y p} {f g : Maps A Y}

theorem homotopy (hf : Supported K f) (hg : Supported K g) (q : ℕ) (hq : q ≤ p) :
    ∃ H : Chain Y q →ₗ[ℤ] C A (q+1), (∀ s, H (unitChain Y s) ∈ loc A (K.K q s) (q+1)) ∧
      ∀ z, NoBoundary z → d q (H z) = f q z - g q z := by
  induction q with
  | zero =>
    have hv (s : Y _⦋0⦌) : Bounds (K.K 0 s)
        (f 0 (unitChain Y s) - g 0 (unitChain Y s)) := by
      apply K.fill 0 hq s _ (Submodule.sub_mem _ (hf.mem 0 hq s) (hg.mem 0 hq s))
      exact reduced_zero (by rw [map_sub,hf.degree s,hg.degree s,sub_self])
    choose H hm he using hv
    let D := SimplicialChains.lift Y 0 H
    have hd : (LocalChains.d 0).comp D = f 0 - g 0 := by
      apply SimplicialChains.linearMap_ext
      intro s
      unfold D
      rw [LinearMap.comp_apply,SimplicialChains.lift_generator]
      exact he s
    refine ⟨D,?_,fun z _ => DFunLike.congr_fun hd z⟩
    intro s
    unfold D
    rw [unitChain,SimplicialChains.lift_generator]
    exact hm s
  | succ q ih =>
    obtain ⟨H,hm,he⟩ := ih (by omega)
    let F : Chain Y (q+1) →ₗ[ℤ] C A (q+1) :=
      f (q+1) - g (q+1) - H.comp (delta Y q)
    have hv (s : Y _⦋q+1⦌) : Bounds (K.K (q+1) s) (F (unitChain Y s)) := by
      apply K.fill (q+1) hq
      · apply Submodule.sub_mem
        · exact Submodule.sub_mem _ (hf.mem _ hq _) (hg.mem _ hq _)
        · exact map_boundary _ H s fun i => mono (K.face q hq s i) (hm _)
      · apply reduced_succ
        unfold F
        rw [LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply,
          map_sub,map_sub,hf.comm q hq,hg.comm q hq,he _ (boundary_cycle _),sub_self]
    choose G hmem heq using hv
    let D := SimplicialChains.lift Y (q+1) G
    have hd : (LocalChains.d (q+1)).comp D = F := by
      apply SimplicialChains.linearMap_ext
      intro s
      unfold D
      rw [LinearMap.comp_apply,SimplicialChains.lift_generator]
      exact heq s
    refine ⟨D,?_,?_⟩
    · intro s
      unfold D
      rw [unitChain,SimplicialChains.lift_generator]
      exact hmem s
    · intro z hz
      have hv : delta Y q z = 0 := hz q rfl
      have hv' := DFunLike.congr_fun hd z
      unfold D F at hv'
      rw [LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
        hv,map_zero,sub_zero] at hv'
      exact hv'

theorem homologous (hf : Supported K f) (hg : Supported K g) (z : Chain Y p) (hz : NoBoundary z) :
    ∃ v : C A (p+1), d p v = f p z - g p z := by
  obtain ⟨H,_,he⟩ := homotopy hf hg p le_rfl
  exact ⟨H z,he z hz⟩

end SmallCarrier

end ANNS.ChapterIII.IntersectionCup
