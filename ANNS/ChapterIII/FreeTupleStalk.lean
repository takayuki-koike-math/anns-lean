module

public import ANNS.ChapterIII.RelationStalk

/-! # ANNS III.1.35. Finite free stalks in coordinates -/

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

open Slice
open Oka.Transfer (rst)

/-- The linear map sending a vector of coefficients to a finite linear combination.
Only the left module structure is used. -/
def combination {A P : Type} [Ring A] [AddCommGroup P] [Module A P]
    [Fintype I] (v : I → P) : (I → A) →ₗ[A] P where
  toFun a := ∑ i, a i • v i
  map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a b := by
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum, smul_assoc]

abbrev FreeOn (R : RingSheaf X) (U : Opens X) (I : Type) :=
  (realize R U).obj (SheafOfModules.free I)

abbrev basis (R : RingSheaf X) (D : Opens U) (i : I) : Sec (FreeOn R U I) D :=
  freeBasisSection (R.over U) (up D) i

theorem basis_res {D E : Opens U} (j : D ≤ E) (i : I) :
    rst (FreeOn R U I) j (basis R E i) = basis R D i :=
  freeBasis_res (R.over U) (inc j) i

abbrev basisAt (R : RingSheaf X) (p : U) (i : I) : fiber (FreeOn R U I) p :=
  germ (FreeOn R U I) (show p ∈ (⊤ : Opens U) from trivial) (basis R ⊤ i)

theorem basis_germ {D : Opens U} {p : U} (h : p ∈ D) (i : I) :
    germ (FreeOn R U I) h (basis R D i) = basisAt R p i := by
  rw [← basis_res (R := R) (show D ≤ (⊤ : Opens U) from le_top) i, germ_res]

variable [Fintype I]

abbrev vectorAt (R : RingSheaf X) (p : U) :=
  combination (A := ringAt (ring R U) p) (fun i : I ↦ basisAt R p i)

theorem vector_germ {D : Opens U} {p : U} (h : p ∈ D)
    (a : I → Coeff (ring R U) D) :
    germ (FreeOn R U I) h (freeVector (R.over U) (up D) a) =
      vectorAt (I := I) R p (fun i ↦ germR (ring R U) h (a i)) := by
  change germ (FreeOn R U I) h (∑ i, a i • basis R D i) =
    ∑ i, germR (ring R U) h (a i) • basisAt R p i
  rw [map_sum]
  simp only [germ_act, basis_germ]

theorem vectorAt_surjective (R : RingSheaf X) (p : U) :
    Function.Surjective (vectorAt (I := I) R p) := by
  classical
  intro z
  obtain ⟨W,_,hw,t,rfl⟩ := smaller (M := FreeOn R U I) (show p ∈ (⊤ : Opens U) from trivial) z
  let a (i : I) : Coeff (ring R U) W := freeCoordinate (R.over U) (up W) i t
  refine ⟨fun i ↦ germR (ring R U) hw (a i),?_⟩
  refine (vector_germ (R := R) hw a).symm.trans ?_
  exact congrArg (germ (FreeOn R U I) hw)
    (free_section_decomposition (R.over U) (up W) t).symm

theorem vectorAt_injective (R : RingSheaf X) (p : U) :
    Function.Injective (vectorAt (I := I) R p) := by
  classical
  intro a b h
  obtain ⟨V,_,hv,f,hf⟩ := coefficient_representatives
    (R := ring R U) (show p ∈ (⊤ : Opens U) from trivial) a
  obtain ⟨W,_,hw,g,hg⟩ := coefficient_representatives
    (R := ring R U) (show p ∈ (⊤ : Opens U) from trivial) b
  have eq : germ (FreeOn R U I) hv (freeVector (R.over U) (up V) f) =
      germ (FreeOn R U I) hw (freeVector (R.over U) (up W) g) := by
    rw [vector_germ,vector_germ,funext hf,funext hg]
    exact h
  obtain ⟨T,ht,j,k,he⟩ := agree_near hv hw _ _ eq
  change res _ (inc j) (freeVector (R.over U) (up V) f) =
    res _ (inc k) (freeVector (R.over U) (up W) g) at he
  rw [freeVector_res, freeVector_res] at he
  funext i
  have hi := congrArg (freeCoordinate (R.over U) (up T) i) he
  rw [freeCoordinate_vector,freeCoordinate_vector] at hi
  rw [← hf i,← hg i,← germR_res j ht,← germR_res k ht]
  exact congrArg (germR (ring R U) ht) hi

/-- This identifies the basis germs as the standard basis, including rank zero. -/
def freeStalk (R : RingSheaf X) (p : U) (I : Type) [Fintype I] :
    (I → ringAt (ring R U) p) ≃ₗ[ringAt (ring R U) p] fiber (FreeOn R U I) p :=
  LinearEquiv.ofBijective (vectorAt R p) ⟨vectorAt_injective R p, vectorAt_surjective R p⟩

end ANNS.ChapterIII.Coherence
