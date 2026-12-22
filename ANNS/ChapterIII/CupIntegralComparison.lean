module

public import ANNS.ChapterIII.CupFixedPairing

/-! # ANNS III.2 (202)–(203) on a single integral cycle

A cycle representing integration on every scalar form evaluates the ordinary
integer Chern cup products for every tuple of line bundles. The definition
of the resulting Picard pairing uses no metrics.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 6000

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
open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext

variable {M : TopCat.{0}} {A : Atlas M} {p n : ℕ} {K : Type}
open ChartedSubdivision SubcomplexChains

namespace ChartedSubdivision

/-- The ordinary singular chain obtained by forgetting the chart condition. -/
def singularChain (z : Chain (Space A) p) : Chain (singular M) p :=
  ((inclusion (charted A)).f p).hom z

theorem singularClosed {z : Chain (Space A) p} (hz : NoBoundary z) :
    NoBoundary (singularChain z) := by
  intro m e
  rw [singularChain,← inclusion_boundary,hz m e,map_zero]

theorem evaluate_inclusion {z : Chain (Space A) p} (hz : NoBoundary z)
    (v : Cohomology (singular M) ℤ p) :
    evaluate ℤ z hz (cohomologyPullback ℤ (charted A).ι p v) =
      evaluate ℤ (singularChain z) (singularClosed hz) v := by
  obtain ⟨a,rfl⟩ := (B (singular M) ℤ p).mkQ_surjective v
  change (functionEquiv (Space A) ℤ p).symm (pullback ℤ (charted A).ι p a.val) z =
    (functionEquiv (singular M) ℤ p).symm a.val (singularChain z)
  rw [functionEquiv_symm_pullback]
  rfl

/-- Every charted integral cycle, with arbitrary integer coefficients, gives
the expected Chern period on its underlying ordinary singular cycle. -/
theorem ordinary_period [T2Space M] [CompactSpace M] (h : IsComplexSpace A.object)
    [Finite K] (f : K → Factor A) (ks : List K) (e : 2*ks.length = p)
    (z : Chain (Space A) p) (hz : NoBoundary z) :
    valueAt ℂ z ((diagram A).periods p (ChernProduct.product (ks.map f))) =
      (evaluate ℤ (singularChain z) (singularClosed hz)
        (cupInDegree (singularClass h ∘ f) ks e) : ℂ) := by
  subst p
  have he := congrArg (evaluate ℂ z hz) (charted_class h f ks)
  rw [evaluate_proj] at he
  refine he.trans ?_
  rw [cupInDegree,← evaluate_inclusion hz]
  generalize cohomologyPullback ℤ (charted A).ι _ _ = v
  obtain ⟨a,rfl⟩ := (B (Space A) ℤ _).mkQ_surjective v
  exact value_cast ℂ z a.val

end ChartedSubdivision

variable [T2Space M] [CompactSpace M] {b : A.Pure n}

/-- A charted integer cycle normalized by integration, with no chosen metric. -/
structure IntegralCycle (b : A.Pure n) where
  z : Chain (Space A) (2*n)
  closed : NoBoundary z
  integral : ∀ [MeasurableSpace M] [BorelSpace M] (g : Fundamental.Metric b)
      (α : ScalarForm A), Hodge.integral g α = valueAt ℂ z ((diagram A).periods (2*n) α)

namespace IntegralCycle

/-- Normalization for one Hermitian metric implies normalization for every metric. -/
def ofIntegral [μ : MeasurableSpace M] [BorelSpace M] (g : Fundamental.Metric b)
    (z : Chain (Space A) (2*n)) (hz : NoBoundary z)
    (hi : ∀ α : ScalarForm A, Hodge.integral g α = valueAt ℂ z ((diagram A).periods (2*n) α)) :
    IntegralCycle b where
  z := z
  closed := hz
  integral := by
    intro ν hν G α
    have h₁ : μ = borel M := BorelSpace.measurable_eq
    have h₂ : ν = borel M := BorelSpace.measurable_eq
    subst μ
    subst ν
    let _ := borel M
    let _ : BorelSpace M := ⟨rfl⟩
    exact (Hodge.integral_independent G g α
      (fun _ _ _ h => (h trivial).elim) isCompact_univ).trans (hi α)

variable (R : IntegralCycle b)

/-- Evaluation of ordinary integral cohomology on the underlying singular cycle. -/
def value : Ordinary M (2*n) →ₗ[ℤ] ℤ :=
  (evaluate ℤ (singularChain R.z) (singularClosed R.closed)).comp
    (singIso M (2*n)).symm.toLinearMap

def picNumber (L : Fin n → Picard.Classes A.object) : ℤ := R.value (classProduct A L)

section
variable [MeasurableSpace M] [BorelSpace M] (g : Fundamental.Metric b)

/-- Formula (203) with one cycle for all tuples. -/
theorem formula_203 (f : Fin n → Factor A) :
    topNumber g f =
      (R.value (ordinaryProduct fun i => ordinaryC1 (space A) (f i).obj) : ℂ) := by
  have he := ordinary_period (space A) f (List.ofFn id)
    (by simp : 2*(List.ofFn (id : Fin n → Fin n)).length = 2*n) R.z R.closed
  rw [List.map_ofFn,Function.comp_id,← R.integral g] at he
  rw [value,ordinaryProduct,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact he

/-- Formula (202) with the ordinary integral cup product. -/
theorem formula_202 {a : A.Pure 2} (S : IntegralCycle a) (G : Fundamental.Metric a)
    (v w : Factor A) :
    intersection G v.metric w.metric =
      (S.value (ordinaryCup (ordinaryC1 (space A) v.obj) (ordinaryC1 (space A) w.obj)) : ℂ) := by
  rw [← ChernProduct.formula_202,S.formula_203 G ![v,w],ordinaryProduct_pair]
  rfl

include R in
theorem integral_exists (f : Fin n → Factor A) :
    ∃! m : ℤ,topNumber g f = (m : ℂ) := by
  have he := R.formula_203 g f
  exact ⟨_,he,fun _ e => Int.cast_injective (α:=ℂ) (e.symm.trans he)⟩

theorem picNumber_curvature (f : Fin n → Factor A) :
    (R.picNumber (fun i => Line.cl (f i).obj) : ℂ) = topNumber g f :=
  (R.formula_203 g f).symm

theorem picNumber_cast (L : Fin n → Picard.Classes A.object) :
    (R.picNumber L : ℂ) = topNumber g (equipped A ∘ L) := by
  simpa only [Function.comp_apply,equipped_class] using
    R.picNumber_curvature g (equipped A ∘ L)

end

theorem picNumber_perm (L : Fin n → Picard.Classes A.object) (σ : Equiv.Perm (Fin n)) :
    R.picNumber (L ∘ σ) = R.picNumber L := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let g := Tangent.Hermitian.choose b
  apply Int.cast_injective (α:=ℂ)
  rw [R.picNumber_cast g,R.picNumber_cast g]
  exact ChernProduct.formula_203 g (equipped A ∘ L) σ

theorem picNumber_add (L : Fin n → Picard.Classes A.object) (i : Fin n)
    (u v : Picard.Classes A.object) :
    R.picNumber (update L i (u+v)) =
      R.picNumber (update L i u) + R.picNumber (update L i v) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    let _ := borel M
    let _ : BorelSpace M := ⟨rfl⟩
    let g := Tangent.Hermitian.choose b
    let σ := Equiv.swap (0 : Fin (n+1)) i
    let r := List.ofFn (fun j : Fin n => equipped A (L (σ j.succ)))
    have hv (t : Picard.Classes A.object) :
        List.ofFn (equipped A ∘ (update L i t ∘ σ)) = equipped A t :: r := by
      have hs : σ 0 = i := Equiv.swap_apply_left _ _
      rw [List.ofFn_succ,Function.comp_apply,Function.comp_apply,hs,update_self]
      congr 1
      apply congrArg List.ofFn
      funext j
      exact congrArg (equipped A)
        (update_of_ne (fun hh => Fin.succ_ne_zero j (σ.injective (hh.trans hs.symm))) _ _)
    rw [← R.picNumber_perm (update L i (u+v)) σ,← R.picNumber_perm (update L i u) σ,
      ← R.picNumber_perm (update L i v) σ]
    apply Int.cast_injective (α:=ℂ)
    simp only [Int.cast_add,R.picNumber_cast g,topNumber,hv]
    exact (ChernProduct.Trace.manifold g).head_add r
      (cl_add (space A) (equipped A u) (equipped A v) (equipped A (u+v))
        (by simp only [equipped_class]))

/-- Symmetric multilinear intersection pairing by ordinary singular evaluation. -/
def pairing : MultilinearMap (RingHom.id ℤ) (fun _ : Fin n => Picard.Classes A.object) ℤ :=
  MultilinearMap.mk' R.picNumber R.picNumber_add fun L i z u =>
    map_zsmul (AddMonoidHom.mk' (fun v => R.picNumber (update L i v))
      (R.picNumber_add L i)) z u

theorem pairing_ordinary (L : Fin n → Picard.Classes A.object) :
    R.pairing L = R.value (classProduct A L) := rfl

theorem pairing_perm (L : Fin n → Picard.Classes A.object) (σ : Equiv.Perm (Fin n)) :
    R.pairing (L ∘ σ) = R.pairing L := R.picNumber_perm L σ

section
variable [MeasurableSpace M] [BorelSpace M] (g : Fundamental.Metric b)

theorem pairing_cast (L : Fin n → Picard.Classes A.object) :
    (R.pairing L : ℂ) = topNumber g (equipped A ∘ L) :=
  R.picNumber_cast g L

theorem pairing_curvature (f : Fin n → Factor A) :
    (R.pairing (fun i => Line.cl (f i).obj) : ℂ) = topNumber g f :=
  R.picNumber_curvature g f

theorem pairing_surface {a : A.Pure 2} (S : IntegralCycle a) (G : Fundamental.Metric a)
    (v w : Factor A) :
    (S.pairing ![Line.cl v.obj,Line.cl w.obj] : ℂ) = intersection G v.metric w.metric := by
  rw [← ChernProduct.formula_202]
  have he : ![Line.cl v.obj,Line.cl w.obj] =
      fun i => Line.cl (![v,w] i).obj := by funext i; fin_cases i <;> rfl
  rw [he,S.pairing_curvature G]

end

theorem pairing_independent (S : IntegralCycle b) : R.pairing = S.pairing := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let g := Tangent.Hermitian.choose b
  apply MultilinearMap.ext
  intro L
  exact Int.cast_injective (α:=ℂ) ((R.pairing_cast g L).trans (S.pairing_cast g L).symm)

theorem pairing_eq_fixed {Y : SSet.{0}} {T : Type} [Fintype T]
    (P : OrientedCells A (2*n) Y T) : R.pairing = fixedPairing b P := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let g := Tangent.Hermitian.choose b
  apply MultilinearMap.ext
  intro L
  exact Int.cast_injective (α:=ℂ) ((R.pairing_cast g L).trans (fixedValue_cast P g L).symm)

/-- Compatibility with the earlier pairing whenever its input is available. -/
theorem pairing_eq (ht : Triangulable A (2*n)) : R.pairing = IntersectionCup.pairing b ht := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let g := Tangent.Hermitian.choose b
  apply MultilinearMap.ext
  intro L
  exact Int.cast_injective (α:=ℂ)
    ((R.pairing_cast g L).trans (IntersectionCup.pairing_cast ht g L).symm)

end IntegralCycle
end ANNS.ChapterIII.IntersectionCup
