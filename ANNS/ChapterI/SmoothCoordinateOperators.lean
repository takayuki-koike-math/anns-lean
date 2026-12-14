module

public import ANNS.ChapterI.SmoothGluing
public import ANNS.ChapterI.FrechetClosedGraph

/-! # Smooth coordinate operators for ANNS I.8.14

Point evaluations detect the closed graph of a linear operator on actual smooth
function spaces. This proves continuity of smooth pullback, multiplication by a
smooth coefficient, and the finite matrix operators used in bundle transitions.
The hypotheses on the open sets and their compact covers are ordinary geometric
data; no estimate or continuity assertion is supplied as an external input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped ContDiff

namespace ANNS.SmoothFunctions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (K : CompactCover U) (L : CompactCover V)
    (hK : K.CoversLocally) (hL : L.CoversLocally)

include hK hL in
/-- A linear operator into C∞ is continuous if all its point evaluations are. -/
theorem continuous_of_evaluations (g : Space hU K →ₗ[ℂ] Space hV L)
    (hg : ∀ x ∈ V, Continuous (fun f : Space hU K ↦ (g f).val x)) : Continuous g := by
  let : CompleteSpace (Space hU K) := completeSpace hU K hK
  let : CompleteSpace (Space hV L) := completeSpace hV L hL
  let : ContinuousSMul ℝ (Space hU K) := IsScalarTower.continuousSMul ℂ
  let : ContinuousSMul ℝ (Space hV L) := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ (Space hU K) := (withSeminorms hU K).toLocallyConvexSpace
  let : LocallyConvexSpace ℝ (Space hV L) := (withSeminorms hV L).toLocallyConvexSpace
  apply FrechetClosedGraph.continuous_of_graph_closed (g.restrictScalars ℝ)
  have hc : IsClosed {p : Space hU K × Space hV L |
      ∀ x : V, p.2.val x.val = (g p.1).val x.val} := by
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_eq
      ((evaluation hV L x.val x.property).continuous.comp continuous_snd)
      ((hg x.val x.property).comp continuous_fst)
  convert hc using 1
  ext p
  change (p.2 = g p.1) ↔ ∀ x : V, p.2.val x.val = (g p.1).val x.val
  constructor
  · intro hp x
    rw [hp]
  · intro hp
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ V
    · exact hp ⟨x,hx⟩
    · rw [p.2.property.2 x hx,(g p.1).property.2 x hx]

variable (φ : F → E) (hφ : ContDiffOn ℝ ∞ φ V) (hφU : MapsTo φ V U)

/-- Pullback by a smooth map, represented by zero extension outside the source. -/
def pullbackLM : Functions U →ₗ[ℂ] Functions V where
  toFun f := ⟨V.indicator (fun x ↦ f.val (φ x)),
    (f.property.1.comp hφ hφU).congr (fun x hx ↦ indicator_of_mem hx _),
    fun x hx ↦ indicator_of_notMem hx _⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ V <;> simp [hx]
  map_smul' c f := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ V <;> simp [hx]

theorem pullbackLM_apply (f : Functions U) {x : F} (hx : x ∈ V) :
    (pullbackLM φ hφ hφU f).val x = f.val (φ x) := by
  change V.indicator (fun y ↦ f.val (φ y)) x = f.val (φ x)
  exact indicator_of_mem hx _

/-- Smooth changes of base coordinates act continuously on the C∞ topology. -/
def pullback : Space hU K →L[ℂ] Space hV L where
  toLinearMap := pullbackLM φ hφ hφU
  cont := continuous_of_evaluations hU hV K L hK hL _ (by
    intro x hx
    convert (evaluation hU K (φ x) (hφU hx)).continuous using 1
    funext f
    exact pullbackLM_apply φ hφ hφU f hx)

variable (a : E → ℂ) (ha : ContDiffOn ℝ ∞ a U)

/-- Multiplication by a fixed smooth coefficient is complex linear. -/
def multiplyLM : Functions U →ₗ[ℂ] Functions U where
  toFun f := ⟨fun x ↦ a x * f.val x,ha.mul f.property.1,
    fun x hx ↦ by simp only [f.property.2 x hx,mul_zero]⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    exact mul_add _ _ _
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change a x * (c * f.val x) = c * (a x * f.val x)
    ring

/-- Smooth multiplication is continuous for all compact derivative seminorms. -/
def multiply : Space hU K →L[ℂ] Space hU K where
  toLinearMap := multiplyLM a ha
  cont := continuous_of_evaluations hU hU K K hK hK _ (by
    intro x hx
    exact continuous_const.mul (evaluation hU K x hx).continuous)

/-- A smooth matrix and a smooth base map give the actual bundle transition operator. -/
def matrixPullback {r s : ℕ} (A : Fin s → Fin r → F → ℂ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) V) :
    (Fin r → Space hU K) →L[ℂ] (Fin s → Space hV L) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j : Fin r,
    (multiply hV L hL (A i j) (hA i j)).comp
      ((pullback hU hV K L hK hL φ hφ hφU).comp (ContinuousLinearMap.proj j))

theorem matrixPullback_apply {r s : ℕ} (A : Fin s → Fin r → F → ℂ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) V) (f : Fin r → Space hU K)
    (i : Fin s) {x : F} (hx : x ∈ V) :
    (matrixPullback hU hV K L hK hL φ hφ hφU A hA f i).val x =
      ∑ j : Fin r, A i j x * (f j).val (φ x) := by
  simp [matrixPullback,multiply,multiplyLM,pullback,pullbackLM]
  apply Finset.sum_congr rfl
  intro j _
  change A i j x * V.indicator (fun y ↦ (f j).val (φ y)) x = _
  rw [indicator_of_mem hx]

end ANNS.SmoothFunctions
