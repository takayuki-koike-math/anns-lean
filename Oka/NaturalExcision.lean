module

public import Oka.NaturalClosedFibre

/-! Closed excision along any closed parametrization of a fibre, natural on sheaves supported there. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Canonical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Serre Resolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (a : M ⟶ N) (I : InjectiveResolution M) (J : InjectiveResolution N)
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {p : Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable [T1Space Y] (h : OverPoint f p M) (k : OverPoint f p N)
variable (q : ℕ)
variable (c : ℂ →+* Coeff S ⊤)
open ComplexStalk



open scoped Oka.Grauert.ClosedSupport
variable {Z : Type} [TopologicalSpace Z] {j : TopCat.of Z ⟶ TopCat.of X}
variable (hj : Topology.IsClosedEmbedding j) (hm : moduleSupport M ⊆ range j)
variable (hn : moduleSupport N ⊆ range j)


def via [T2Space Z] :
    let _ := ClosedSupport.complex j ((pull σ ⊤).comp c) M q
    G c (((direct σ).rightDerived q).obj M) p ≃ₗ[ℂ] ClosedSupport.space j M q :=
  let _ := complexModule ((pull σ ⊤).comp c) M q
  let _ := ClosedSupport.complex j ((pull σ ⊤).comp c) M q
  (ambient σ h q c).trans (ClosedSupport.linear hj _ hm q)

def viaMap (j : TopCat.of Z ⟶ TopCat.of X) :
    let _ := ClosedSupport.complex j ((pull σ ⊤).comp c) M q
    let _ := ClosedSupport.complex j ((pull σ ⊤).comp c) N q
    ClosedSupport.space j M q →ₗ[ℂ] ClosedSupport.space j N q :=
  ClosedSupport.induced (ClosedSupport.inverseImage j) q ((pull σ ⊤).comp c) a

theorem via_natural_map [T2Space Z] (x : G c (((direct σ).rightDerived q).obj M) p) :
    let _ := ClosedSupport.complex j ((pull σ ⊤).comp c) M q
    let _ := ClosedSupport.complex j ((pull σ ⊤).comp c) N q
    via σ k q c hj hn (morph c p (((direct σ).rightDerived q).map a) x) =
      viaMap a σ q c j (via σ h q c hj hm x) := by
  let _ := complexModule ((pull σ ⊤).comp c) M q
  let _ := complexModule ((pull σ ⊤).comp c) N q
  let _ := ClosedSupport.complex j ((pull σ ⊤).comp c) M q
  let _ := ClosedSupport.complex j ((pull σ ⊤).comp c) N q
  rw [via,LinearEquiv.trans_apply,ambient_natural a σ h k]
  exact ClosedSupport.natural hj (ClosedSupport.supported hm)
    (ClosedSupport.supported hn) (mapAb a) q (ambient σ h q c x)

end Oka.Grauert.Canonical
