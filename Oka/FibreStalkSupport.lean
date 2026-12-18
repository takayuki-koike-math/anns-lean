module

public import Oka.FibreStalkNatural

/-! Exact computation of the closed support for finite direct images, with no finite-generation assumption. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreStalk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable (hd : (pull σ ⊤).comp c = d)


include c

theorem push_zero_iff [T2Space X] (h : FiniteOver f) (V : Opens Y) :
    ZeroOn (push σ M) V ↔ ZeroOn M (pre f V) := by
  let d : ℂ →+* Coeff R ⊤ := (pull σ ⊤).comp c
  have a : ZeroOn (push σ M) V ↔ ∀ p ∈ V, Subsingleton (G c (push σ M) p) := by
    have e := zero_on_iff (f := 𝟙 (TopCat.of Y)) c (push σ M) V
    refine ⟨fun hv p hp => e.mp hv p hp ⟨p,rfl⟩,fun hv => e.mpr ?_⟩
    intro p hp x
    have he : x.val = p := x.property
    exact hv x.val (by rwa [he])
  rw [a,zero_on_iff d M V]
  exact forall_congr' fun p => forall_congr' fun _ => zero_iff σ c d M rfl h p

theorem support [T2Space X] (h : FiniteOver f) :
    moduleSupport (push σ M) = f '' moduleSupport M := by
  ext p
  constructor
  · intro hp
    by_contra hn
    obtain ⟨V,hv,i⟩ := h.closed p (offSupport M) (fun x he => hn ⟨x.val,he,x.property⟩)
    exact hp ⟨V,hv,(push_zero_iff σ c M h V).mpr (zeroOn_iff.mpr i)⟩
  · rintro ⟨x,hx,rfl⟩ ⟨V,hv,t⟩
    exact hx ⟨pre f V,hv,(push_zero_iff σ c M h V).mp t⟩

def via (c : ℂ →+* Coeff S ⊤) (p : Y) {F H : SheafOfModules.{0} S}
    (e : F ≅ H) : G c F p ≃ₗ[ℂ] G c H p :=
  LinearEquiv.ofBijective (morph c p e.hom)
    ⟨ComplexStalk.injective c _ _,onto c p _⟩
end Oka.Grauert.FibreStalk
