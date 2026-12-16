module

public import ANNS.ChapterIII.UniformRelations

/-! # ANNS III.1.36, 38 and 41. Identifying the unit module stalk with the ring stalk -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Coherence
open ChapterII.SheafModules
open Oka.SiteSections

variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {M : SheafOfModules.{0} R} {U V W : Opens X} {x : X} {I : Type}

open SheafOfModules
open Oka.Transfer (ρ rst)

def scalarMap (R : RingSheaf X) (x : X) : ringAt R x →ₗ[ringAt R x] fiber (unit R) x where
  toFun a := a • germ (unit R) (show x ∈ (⊤ : Opens X) from trivial) (1 : Coeff R ⊤)
  map_add' a b := add_smul a b _
  map_smul' a b := mul_smul a b _

theorem scalarMap_germ (h : x ∈ U) (s : Coeff R U) :
    scalarMap R x (germR R h s) = germ (unit R) h s := by
  have one : germ (unit R) (show x ∈ (⊤ : Opens X) from trivial) (1 : Coeff R ⊤) =
      germ (unit R) h (1 : Coeff R U) := by
    rw [← germ_res (show U ≤ (⊤ : Opens X) from le_top) h]
    exact congrArg (germ (unit R) h) (map_one (ρ R le_top))
  change germR R h s • germ (unit R) (show x ∈ (⊤ : Opens X) from trivial) (1 : Coeff R ⊤) = _
  rw [one,← germ_act]
  exact congrArg (germ (unit R) h) (mul_one s)

theorem scalarMap_bijective (R : RingSheaf X) (x : X) :
    Function.Bijective (scalarMap R x) := by
  constructor
  · intro a b e
    obtain ⟨U,h,s,rfl⟩ := TopCat.Presheaf.exists_germ_eq (X := TopCat.of X) R.obj a
    obtain ⟨V,k,t,rfl⟩ := TopCat.Presheaf.exists_germ_eq (X := TopCat.of X) R.obj b
    change scalarMap R x (germR R h s) = scalarMap R x (germR R k t) at e
    rw [scalarMap_germ,scalarMap_germ] at e
    obtain ⟨W,hw,i,j,he⟩ := agree_near h k _ _ e
    exact (germR_res i hw s).symm.trans
      ((congrArg (germR R hw) he).trans (germR_res j hw t))
  · intro z
    obtain ⟨U,_,h,s,rfl⟩ := smaller (show x ∈ (⊤ : Opens X) from trivial) z
    exact ⟨germR R h s,scalarMap_germ h _⟩

def unitStalk (R : RingSheaf X) (x : X) :
    ringAt R x ≃ₗ[ringAt R x] fiber (unit R) x :=
  LinearEquiv.ofBijective _ (scalarMap_bijective R x)

theorem unitStalk_germ (h : x ∈ U) (s : Coeff R U) :
    (unitStalk R x).symm (germ (unit R) h s) = germR R h s :=
  (unitStalk R x).symm_apply_eq.mpr (scalarMap_germ h s).symm

/-- Scalar-only formulation of the finite relations property. -/
theorem scalar_generators [Fintype I] (h : CoherentRing R) (s : I → Coeff R U)
    (p : X) (hp : p ∈ U) :
    ∃ (V : Opens X) (i : V ≤ U) (_ : p ∈ V) (L : Type) (_ : Fintype L)
      (G : L → I → Coeff R V),
      (∀ l, ∑ u, G l u * ρ R i (s u) = 0) ∧
      ∀ (x : X) (k : x ∈ V) (a : I → ringAt R x),
        ∑ u, a u * germR R (i k) (s u) = 0 →
        ∃ b : L → ringAt R x, ∀ u, (∑ l, b l * germR R k (G l u)) = a u := by
  obtain ⟨V,i,hv,L,fl,G,hG,gen⟩ := Coherent.uniform (M := unit R) h (U := U) s p hp
  refine ⟨V,i,hv,L,fl,G,hG,fun x k a ha ↦ gen x k a ?_⟩
  apply (unitStalk R x).symm.injective
  rw [map_sum,map_zero]
  refine Eq.trans (Finset.sum_congr rfl (fun j _ ↦ ?_)) ha
  rw [map_smul,unitStalk_germ]
  rfl

end ANNS.ChapterIII.Coherence
