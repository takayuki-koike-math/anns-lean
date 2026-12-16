module

public import Oka.NaturalFibreStalk
public import Oka.ClosedFibre

/-! For a module carried by the fibre, its derived stalk computes cohomology on that fibre functorially. -/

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


open OnFibre
open scoped Oka.Grauert.ClosedSupport

def onFibre [T2Space X] :
    let _ := scalarModule f p ((pull σ ⊤).comp c) M q
    G c (((direct σ).rightDerived q).obj M) p ≃ₗ[ℂ] (restrict f p M).H q :=
  let _ := complexModule ((pull σ ⊤).comp c) M q
  let _ := scalarModule f p ((pull σ ⊤).comp c) M q
  (ambient σ h q c).trans (excision h _ q)

def onMap :
    let _ := scalarModule f p ((pull σ ⊤).comp c) M q
    let _ := scalarModule f p ((pull σ ⊤).comp c) N q
    (restrict f p M).H q →ₗ[ℂ] (restrict f p N).H q :=
  ClosedSupport.induced (ClosedSupport.inverseImage (inclusion f p)) q ((pull σ ⊤).comp c) a

theorem natural [T2Space X] (x : G c (((direct σ).rightDerived q).obj M) p) :
    let _ := scalarModule f p ((pull σ ⊤).comp c) M q
    let _ := scalarModule f p ((pull σ ⊤).comp c) N q
    onFibre σ k q c (morph c p (((direct σ).rightDerived q).map a) x) =
      onMap (p := p) a σ q c (onFibre σ h q c x) := by
  let _ := complexModule ((pull σ ⊤).comp c) M q
  let _ := complexModule ((pull σ ⊤).comp c) N q
  let _ := scalarModule f p ((pull σ ⊤).comp c) M q
  let _ := scalarModule f p ((pull σ ⊤).comp c) N q
  rw [onFibre,LinearEquiv.trans_apply,ambient_natural a σ h k]
  exact ClosedSupport.natural (closed f p) (ClosedSupport.supported (supported h))
    (ClosedSupport.supported (supported k)) (mapAb a) q (ambient σ h q c x)

end Oka.Grauert.Canonical
