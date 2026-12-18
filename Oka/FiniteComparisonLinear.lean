module

public import Oka.FiniteComparisonCohomology
public import Oka.CohomologyScalars

/-! Linear comparison for the pushforward of a module over a finite map of ringed spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FiniteComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {F G : AbSheaf X} {f : TopCat.of X ⟶ TopCat.of Y}
open Serre
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (M : SheafOfModules.{0} R)


theorem mult_eq (s : Coeff S ⊤) : (directAb f).map (mult M (pull σ ⊤ s)) = mult (push σ M) s := by
  ext V x
  change ρ R (pre_le f (le_top (a := V.unop))) (pull σ ⊤ s) •
    upstairs σ M V.unop x = pull σ V.unop (ρ S le_top s) • upstairs σ M V.unop x
  rw [pull_res]

variable [T2Space X]

def linear (h : FiniteOver f) (c : ℂ →+* Coeff S ⊤) (q : ℕ) :
    let _ := complexModule ((pull σ ⊤).comp c) M q
    let _ := complexModule c (push σ M) q
    (under M).H q ≃ₗ[ℂ] (under (push σ M)).H q := by
  let _ := complexModule ((pull σ ⊤).comp c) M q
  let _ := complexModule c (push σ M) q
  refine { cohomology h (under M) q with map_smul' := ?_ }
  intro a x
  change cohomology h (under M) q (Sheaf.H.map (mult M (pull σ ⊤ (c a))) q x) =
    Sheaf.H.map (mult (push σ M) (c a)) q (cohomology h (under M) q x)
  exact (natural h (mult M (pull σ ⊤ (c a))) q x).trans
    (congrArg (fun a => Sheaf.H.map a q (cohomology h (under M) q x)) (mult_eq σ M _))

end Oka.Grauert.FiniteComparison
