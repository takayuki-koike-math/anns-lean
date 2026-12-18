module

public import Oka.GodementFunctor
public import Oka.ParameterCoherence
public import Oka.ProperSupport

/-! The functorial short exact row preserves the property of being proper on the module support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Godement
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V W : Opens X} (d : ℂ →+* Coeff R ⊤)
variable (M : SheafOfModules.{0} R) {N P : SheafOfModules.{0} R}

abbrev row : ShortComplex (SheafOfModules.{0} R) :=
  ShortComplex.mk (insert d M) (cokernel.π (insert d M)) (cokernel.condition _)

theorem row_exact : (row d M).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (insert d M))
    (inferInstanceAs (Mono (insert d M))) (inferInstanceAs (Epi (cokernel.π (insert d M))))

theorem support_cokernel : moduleSupport (row d M).X₃ ⊆ moduleSupport M :=
  (Parameter.epi_support (sheaf d M) (cokernel.π (insert d M))).trans (support d M)

variable {M}

def arrow (v : M ⟶ N) : row d M ⟶ row d N := by
  refine ShortComplex.homMk v (map d v)
    (cokernel.map _ _ v (map d v) (natural d v).symm) (natural d v).symm ?_
  change map d v ≫ cokernel.π (insert d N) =
    cokernel.π _ ≫ cokernel.map _ _ v (map d v) (natural d v).symm
  simp

variable {Y : Type} [TopologicalSpace Y] {f : TopCat.of X ⟶ TopCat.of Y}

theorem proper_subset (h : ProperSupport f M) (i : moduleSupport N ⊆ moduleSupport M) :
    ProperSupport f N := by
  have j : Topology.IsClosedEmbedding (Set.inclusion i) :=
    Topology.IsClosedEmbedding.of_comp (support_closed M).isClosedEmbedding_subtypeVal.isEmbedding
      (support_closed N).isClosedEmbedding_subtypeVal
  have t := (show IsProperMap (fun x : moduleSupport M => f x.val) from h).comp j.isProperMap
  exact t

theorem proper_middle (h : ProperSupport f M) : ProperSupport f (row d M).X₂ :=
  proper_subset h (support d M)

theorem proper_right (h : ProperSupport f M) : ProperSupport f (row d M).X₃ :=
  proper_subset h (support_cokernel d M)
end Oka.Grauert.Godement
