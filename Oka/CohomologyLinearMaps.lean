module

public import Oka.CohomologyCompute
public import Oka.PointCohomology

/-! Functoriality of cohomology as complex vector spaces, including comparison along an acyclic kernel. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Serre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
open Cartan Stein Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} (c : ℂ →+* Coeff R ⊤)
variable (q : ℕ) {S : ShortComplex (SheafOfModules.{0} R)}


def linearMap (a : M ⟶ N) :
    let _ := complexModule c M q
    let _ := complexModule c N q
    (under M).H q →ₗ[ℂ] (under N).H q := by
  let _ := complexModule c M q
  let _ := complexModule c N q
  let b := (SheafOfModules.toSheaf R).map a
  refine { Sheaf.H.map b q with map_smul' := ?_ }
  intro r x
  change Sheaf.H.map b q (Sheaf.H.map (mult M (c r)) q x) =
    Sheaf.H.map (mult N (c r)) q (Sheaf.H.map b q x)
  rw [← Sheaf.H.map_comp_apply,← Sheaf.H.map_comp_apply,mult_natural]

def linearIso (e : M ≅ N) :
    let _ := complexModule c M q
    let _ := complexModule c N q
    (under M).H q ≃ₗ[ℂ] (under N).H q := by
  let _ := complexModule c M q
  let _ := complexModule c N q
  let i := (SheafOfModules.toSheaf R).mapIso e
  refine LinearEquiv.ofLinearMap (linearMap c q e.hom) (linearMap c q e.inv) ?_ ?_
  · apply LinearMap.ext
    intro x
    change Sheaf.H.map i.hom q (Sheaf.H.map i.inv q x) = x
    rw [← Sheaf.H.map_comp_apply,i.inv_hom_id,Sheaf.H.map_id_apply]
  · apply LinearMap.ext
    intro x
    change Sheaf.H.map i.inv q (Sheaf.H.map i.hom q x) = x
    rw [← Sheaf.H.map_comp_apply,i.hom_inv_id,Sheaf.H.map_id_apply]

def removeKernel (h : S.ShortExact) (hs : Subsingleton ((under S.X₁).H q))
    (ht : Subsingleton ((under S.X₁).H (q+1))) :
    let _ := complexModule c S.X₂ q
    let _ := complexModule c S.X₃ q
    (under S.X₂).H q ≃ₗ[ℂ] (under S.X₃).H q := by
  let _ := complexModule c S.X₂ q
  let _ := complexModule c S.X₃ q
  refine LinearEquiv.ofBijective (linearMap c q S.g) ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := Sheaf.H.longSequence_exact₂ (under_exact h) x hx
    rw [hs.elim y 0,map_zero]
  · intro x
    exact Sheaf.H.longSequence_exact₃ (under_exact h) x rfl (ht.elim _ _)

end Oka.Grauert.Serre
