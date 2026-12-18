module

public import Oka.RegularFactor
public import Oka.StalkVanish

/-! An epimorphism invertible along a fibre induces isomorphisms at the corresponding stalk of every higher direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {z w : Coeff S ⊤} {l m : List (Coeff S ⊤)}

open Principal Horseshoe

theorem derived_bijective (e : M ⟶ N) [Epi e] (h : ProperSupport f (kernel e))
    (hp : p ∉ f '' moduleSupport (kernel e)) :
    Function.Bijective (pushMap u q c p e) := by
  refine ⟨?_,derived_onto u q c p e h hp⟩
  let C := ShortComplex.mk (kernel.ι e) e (kernel.condition e)
  have he : C.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _)
    (inferInstanceAs (Mono (kernel.ι e))) (inferInstanceAs (Epi e))
  have hs : p ∉ moduleSupport (Parameter.image u (kernel e) q) :=
    fun hh => hp (support_direct u.σ h q hh)
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨w,rfl⟩ := (ComplexStalk.exact c p
    ((longExact (direct u.σ) he).middle q).exact v).mp hv
  rw [(off_stalk c p hs).elim w 0,map_zero]

theorem kernel_away (e : M ⟶ N) (d : ℂ →+* Coeff R ⊤)
    (hk : (kernel e).IsFiniteType)
    (h : ∀ x, f x = p → Function.Injective (morph d x e)) :
    p ∉ f '' moduleSupport (kernel e) := by
  rintro ⟨x,hx,hp⟩
  refine Relative.off_of_germs hk (p := x) ?_ hx
  intro U hx s
  have hs : ComplexStalk.germ d (kernel e) hx s = 0 := by
    apply ComplexStalk.injective d (kernel.ι e) x
    apply h x hp
    rw [map_zero,map_zero,ComplexStalk.zero_morph d (kernel.condition e)]
  obtain ⟨V,hv,i,hi⟩ := ComplexStalk.vanishes hs
  exact ⟨V,hv,i,hi⟩

theorem factor_of_stalks [T2Space Y] [LocallyCompactSpace Y] (d : ℂ →+* Coeff R ⊤)
    (hf : ProperSupport f M) (hM : Coherent R M)
    (h : ∀ x, f x = p → Function.Injective (scale T d M x (pull u.σ ⊤ z))) :
    FactorIso u M c p z := by
  let e := Principal.onto T M (pull u.σ ⊤ z)
  have hK := kernel_coherent e hM (Principal.coherent T M _ hM)
  have t : p ∉ f '' moduleSupport (kernel e) := by
    apply kernel_away (f := f) p e d hK.1
    intro x hx v w hv
    apply h x hx
    change morph d x (times T M (pull u.σ ⊤ z)) v = morph d x (times T M (pull u.σ ⊤ z)) w
    rw [← onto_inc,ComplexStalk.comp,ComplexStalk.comp]
    exact congrArg _ hv
  intro i
  exact derived_bijective u (M := M) i c p e (hf.mono (support_kernel e)) t
end Oka.Grauert.RegularSequence
