module

public import Oka.FibreStalkEquivalence

/-! Naturality and detection of vanishing under finite direct image. -/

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


theorem natural (u : M ⟶ N) (p : Y)
    (v : G c (push σ M) p) (x : Fiber f p) :
    toFibre σ c d N hd p (morph c p ((direct σ).map u) v) x =
      morph d x.val u (toFibre σ c d M hd p v x) := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr v (show p ∈ (⊤ : Opens Y) from trivial)
  rw [morph_germ,germ_formula,germ_formula,morph_germ]
  rfl

include hd in
theorem zero_iff [T2Space X] (h : FiniteOver f) (p : Y) :
    Subsingleton (G c (push σ M) p) ↔ ∀ x : Fiber f p, Subsingleton (G d M x.val) := by
  let e := equivalence σ c d M hd h p
  constructor
  · intro h₀ x
    have h' : Subsingleton (∀ i : Fiber f p, G d M i.val) := e.surjective.subsingleton
    constructor
    intro v w
    have a := Subsingleton.elim (Pi.single x v : ∀ i : Fiber f p, G d M i.val) (Pi.single x w)
    simpa using congrFun a x
  · intro h₀
    exact e.injective.subsingleton

theorem zero_on_iff (V : Opens Y) :
    ZeroOn M (pre f V) ↔ ∀ p ∈ V, ∀ x : Fiber f p, Subsingleton (G d M x.val) := by
  constructor
  · intro h p hp x
    suffices t : ∀ w : G d M x.val, w = 0 from
      ⟨fun u v => (t u).trans (t v).symm⟩
    intro w
    obtain ⟨U,i,hu,s,rfl⟩ := repr w (Fibres.atFibre hp x).property
    rw [h i s,at_zero]
  · intro h U i s
    have e (x : U) : germ d M x.property s = 0 := by
      have := h (f x) (i x.property) ⟨x.val,rfl⟩
      exact Subsingleton.elim _ _
    choose W hw j hj using fun x => vanishes (e x)
    apply local_eq M j (fun x hx => ⟨⟨x,hx⟩,hw ⟨x,hx⟩⟩)
    intro x
    rw [hj,rst_zero]
end Oka.Grauert.FibreStalk
