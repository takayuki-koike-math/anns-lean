module

public import ANNS.ChapterII.LogFormPointwise
public import ANNS.ChapterII.LogFormLift
public import ANNS.ChapterII.PrimitiveCoverClass

/-! # ANNS II.3.84 and Exercise II.2, Appendix p.885. The Čech class of the prescribed primitives is the exponential boundary. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive.LogForm

open OrderedCech.TopologicalComparison OrderedCech.Comparison
open NativeCechForms NativeCechFlat NativeIdentityCanonical NativeIdentityFlat
open BundleConnection.Primal
open scoped ContDiff Manifold Topology
attribute [local instance] OrderedCech.has_ext
variable (E : Type) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {κ : Type} (U : κ → Opens M)
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1

open SmoothExponentialSequence ANNS.AlgebraicTopology Bundle
variable (g : C(M,ℂˣ)) (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (fun x ↦ (g x).val))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
theorem branches_of_lift (b : A (scalars E M) U 0)
    (hb : cm U (exponential E M) 0 b =
      OrderedCech.augmentation (units E M) U (smoothSection E g hg)) :
    Branches E U b (fun x ↦ (g x).val) := by
  intro i x hx
  let t : Fin 1 → κ := fun _ ↦ i
  have h : x ∈ OrderedCech.meet U t := fun _ ↦ hx
  rw [ev_of_mem _ _ h]
  exact congrArg (fun f : OrderedCech.S (units E M).obj (OrderedCech.meet U t) ↦
    (f.val ⟨x,h⟩).toMul.val) (congrFun hb t)

include hg in
theorem cech_dlog :
    ∃ (V : M → Opens M) (hv : iSup V = ⊤) (a : ScalarForm E V),
      IsDLog E (fun x ↦ (g x).val) (toScalarSection c₀ hc₀ a.val.val) ∧
      CechPeriod.formsToExt E D 1 (toGlobal E V D hv 1 (ScalarClass E V a)) =
        Sheaf.H.map (coefficient M (fromInteger ℂ 1)) 1 (UnitBoundary.δ g) := by
  obtain ⟨V,hv,b,z,hz,hb,he,hc⟩ := smooth_branches E g hg
  let u := coefficient M (fromInteger ℂ 1)
  have hd : d (GX M ℂ) V 1 (cm V u 1 z) = 0 := by rw [d_cm,hz,map_zero]
  obtain ⟨a,ha,_⟩ := Cover.prescribed E V _ hd _ (complex_jump E V b z he)
  refine ⟨V,hv,a,pointwise E V b _ (branches_of_lift E V g hg b hb) hv a ha.1,?_⟩
  rw [(Cover.example_3_84_cover E V D hv _ hd a).mpr ⟨_,ha⟩,← cl_cm u z hz,kappa_natural,hc]

end ANNS.ChapterII.Primitive.LogForm
