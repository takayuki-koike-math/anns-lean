module

public import Oka.AdicComparison
public import Oka.ComplexNakayama

/-! The stalk of a successive quotient is the literal quotient by the sum of the multiplication images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Parameter ComplexStalk
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {L K N : SheafOfModules.{0} S} {l m : List (Coeff S ⊤)}


theorem lift_through_epi (a : L ⟶ K) [Epi a] {x : G c K p} (h : x ∈ multiples D c p K l) :
    ∃ y ∈ multiples D c p L l, morph c p a y = x := by
  have e : (morph c p (𝟙 K)).range ≤ (morph c p a).range := by
    rw [LinearMap.range_eq_top.mpr (ComplexStalk.onto c p a)]
    exact le_top
  obtain ⟨y,hy,he⟩ := lift_multiples D c p _ _ e h
  exact ⟨y,hy,he.trans (ComplexStalk.id c x)⟩

theorem kernel_out (L : SheafOfModules.{0} S) (l : List (Coeff S ⊤)) :
    multiples D c p L l = (morph c p (π D L l)).ker := by
  induction l generalizing L with
  | nil =>
    ext x
    rw [multiples,π,Submodule.mem_bot,LinearMap.mem_ker]
    exact iff_of_eq ((congrArg (· = 0) (ComplexStalk.id c x)).symm)
  | cons z l ih =>
    let d := cokernel.π (times D L z)
    have e : (scale D c L p z).range = (morph c p d).ker :=
      ComplexStalk.range c p (times D L z)
    ext x
    rw [mem_cons,π,LinearMap.mem_ker,ComplexStalk.comp,← LinearMap.mem_ker,← ih]
    constructor
    · rintro ⟨a,b,hb,rfl⟩
      have he : scale D c L p z a ∈ (morph c p d).ker := e.le ⟨a,rfl⟩
      change morph c p d _ ∈ _
      rw [map_add,LinearMap.mem_ker.mp he,zero_add]
      exact morph_mem D c p d hb
    · intro hx
      obtain ⟨b,hb,he⟩ := lift_through_epi D c p d hx
      have hv : x-b ∈ (morph c p d).ker := by
        rw [LinearMap.mem_ker,map_sub,he]
        exact sub_self _
      obtain ⟨a,ha⟩ := e.ge hv
      exact ⟨a,b,hb,by rw [ha,sub_add_cancel]⟩

def quotientStalk (L : SheafOfModules.{0} S) (l : List (Coeff S ⊤)) :
    residue D c p L l ≃ₗ[ℂ] G c (cut D L l) p :=
  (Submodule.quotEquivOfEq _ _ (kernel_out D c p L l)).trans
    ((morph c p (π D L l)).quotKerEquivOfSurjective (ComplexStalk.onto c p _))

theorem quotientStalk_mk (L : SheafOfModules.{0} S) (l : List (Coeff S ⊤)) (x : G c L p) :
    quotientStalk D c p L l (Submodule.Quotient.mk x) = morph c p (π D L l) x := by
  rw [quotientStalk,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end Oka.Grauert.Adic
