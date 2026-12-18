module

public import Oka.FibreStalkPieces

/-! For a closed map with finite fibres the direct-image stalk is the product of the source stalks over the fibre. -/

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


theorem germ_formula (h : p ∈ U) (s : Sec (push σ M) U) (x : Fiber f p) :
    toFibre σ c d M hd p (germ c _ h s) x =
      germ d M (Fibres.atFibre h x).property (upstairs σ M U s) :=
  congrFun (value_germ σ c d M h s) x

theorem injective (h : FiniteOver f) (p : Y) :
    Function.Injective (toFibre σ c d M hd p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w e
  obtain ⟨U,_,hu,s,rfl⟩ := repr w (show p ∈ (⊤ : Opens Y) from trivial)
  obtain ⟨V,i,hv,he⟩ := zero_near d M h hu (upstairs σ M U s)
    fun x => (germ_formula σ c d M hd hu s x).symm.trans (congrFun e x)
  have hz : rst _ i s = 0 := (upstairs σ M V).injective (he.trans (map_zero _).symm)
  rw [← at_res c i hv s,hz,at_zero]

theorem surjective [T2Space X] (h : FiniteOver f) (p : Y) :
    Function.Surjective (toFibre σ c d M hd p) := by
  intro t
  choose D _ hw s es using fun x : Fiber f p =>
    repr (t x) (show x.val ∈ (⊤ : Opens X) from trivial)
  obtain ⟨V,_,hv,P,i,j,hx,hc,hd'⟩ := pieces h (show p ∈ (⊤ : Opens Y) from trivial) D hw
  obtain ⟨u,eu⟩ := Transfer.glue M j hc hd' fun x => rst M (i x) (s x)
  refine ⟨germ c _ hv ((upstairs σ M V).symm u),funext fun x => ?_⟩
  rw [germ_formula,AddEquiv.apply_symm_apply]
  exact (at_res d (j x) (hx x) u).symm.trans
    ((congrArg (germ d M (hx x)) (eu x)).trans ((at_res d (i x) (hx x) _).trans (es x)))

def equivalence [T2Space X] (h : FiniteOver f) (p : Y) :
    G c (push σ M) p ≃ₗ[ℂ] (∀ x : Fiber f p, G d M x.val) :=
  LinearEquiv.ofBijective _ ⟨injective σ c d M hd h p,surjective σ c d M hd h p⟩
end Oka.Grauert.FibreStalk
