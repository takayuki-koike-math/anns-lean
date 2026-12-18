module

public import Oka.ForsterRankDrop
public import Oka.UniformGerms
public import Oka.AnalyticSpaceSteinExtension

/-! The quotient by a finite tuple of global sections and the kernel of its map on stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]

abbrev quotient (s : I → Sec M ⊤) := cokernel (Presentation.project s)
abbrev quotientMap (s : I → Sec M ⊤) := cokernel.π (Presentation.project s)

theorem quotient_coherent (m : Coherent X.R M) (s : I → Sec M ⊤) :
    Coherent X.R (quotient s) :=
  cokernel_coherent _ (Presentation.tuples_coherent X.coherent).1 m

theorem quotient_ker (s : I → Sec M ⊤) (x : X) (z : G X.scalars M x) :
    morph X.scalars x (quotientMap s) z = 0 ↔
      z ∈ Uniformity.familyAt X.scalars s (show x ∈ (⊤ : Opens X) from trivial) := by
  obtain ⟨V,_,hx,v,rfl⟩ := ComplexStalk.repr z (show x ∈ (⊤ : Opens X) from trivial)
  rw [morph_germ]
  exact Uniformity.cokernel_zero X.scalars s hx v

theorem quotient_vanishes (s : I → Sec M ⊤) (i : I) (x : X) :
    fibreMap (quotientMap s) x (fibreValue (s i) x) = 0 := by
  rw [fibreValue,fibreMap_apply,(quotient_ker s x _).mpr (Uniformity.family_mem X.scalars s _ i)]
  exact map_zero _

theorem quotient_estimate (H : IsStein X.A) (m : Coherent X.R M) (e : Estimate M (k+1)) :
    ∃ s : Sec M ⊤, Estimate (quotient (fun _ : Unit => s)) k := by
  obtain ⟨E,l,d,p,r⟩ := hit_all m (k+1)
  obtain ⟨s,hs⟩ := nonzero_fibres H m l d p
  let t := fun _ : Unit => s
  have w := quotient_coherent m t
  refine ⟨s,estimate_drop m e r w (quotientMap t) (fun x hx => ?_)⟩
  exact number_lt m w (quotientMap t) (fibreValue s x) (hs x hx) (quotient_vanishes t () x)
end Oka.Grauert.Forster
