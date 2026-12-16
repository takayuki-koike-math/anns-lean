module

public import ANNS.ChapterII.TopologicalComparisonCochains

/-! # ANNS II.3.81. Comparison on cohomology, including degree zero

The map on the quotients exists on any family of opens. Preconnected
intersections suffice for its bijectivity, even if the family does not cover.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.Integral

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X} {n : ℕ}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

open ANNS.Integral.CechComplexCoefficients

abbrev cycles (U : ι → Opens X) (G : Type u) [AddCommGroup G] (n : ℕ) :=
  ANNS.Integral.NonnegativeCohomology.cycles (differential (sets U) G) n

abbrev boundaries (U : ι → Opens X) (G : Type u) [AddCommGroup G] (n : ℕ) :=
  ANNS.Integral.NonnegativeCohomology.boundaries (differential (sets U) G) (differential_square (sets U) G) n

theorem closed (a : cycles U G n) : d (GX X G) U n (toSections U G n a.val) = 0 := by
  rw [← toSections_d, show CechCochains.coboundary (sets U) G n a.val = 0 from a.property,map_zero]

def cycleClassAdd (U : ι → Opens X) (G : Type u) [AddCommGroup G] (n : ℕ) :
    cycles U G n →+ Hc (GX X G) U n :=
  (AddMonoidHom.mk' (fun a : cycles U G n ↦ cl _ (closed a))
    (fun a b ↦ (cl_eq_mk _ _ (closed (a+b)) _ (map_add (toSections U G n) a.val b.val)).trans
      (cl_add _ _ (closed a) (closed b))))

def cycleClass (U : ι → Opens X) (G : Type u) [AddCommGroup G] (n : ℕ) :
    cycles U G n →ₗ[ℤ] Hc (GX X G) U n where
  toFun := cycleClassAdd U G n
  map_add' := map_add _
  map_smul' := fun z a ↦ (map_zsmul (cycleClassAdd U G n) z a).trans
    (Int.cast_smul_eq_zsmul ℤ z (cycleClassAdd U G n a)).symm

theorem boundary_le_ker (U : ι → Opens X) (G : Type u) [AddCommGroup G] (n : ℕ) :
    boundaries U G n ≤ (cycleClass U G n).ker := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    rintro _ ⟨a,rfl⟩
    apply (cl_zero_iff _ (closed (U := U) (G := G) (n := n+1) (ANNS.Integral.NonnegativeCohomology.boundary _ (differential_square (sets U) G) n a))).mpr
    exact ⟨toSections U G n a,(toSections_d a).symm⟩

def toCech (U : ι → Opens X) (G : Type u) [AddCommGroup G] (n : ℕ) :
    Cohomology (sets U) G n →ₗ[ℤ] Hc (GX X G) U n :=
  (boundaries U G n).liftQ (cycleClass U G n) (boundary_le_ker U G n)

theorem toCech_mk (a : cycles U G n) :
    toCech U G n (Submodule.Quotient.mk a) = cl _ (closed a) := rfl

theorem zeroClass {K : CochainComplex (ModuleCat.{u} ℤ) ℕ}
    (a : K.X 0) (ha : K.d 0 1 a = 0) (hz : classOf K 0 a ha = 0) : a = 0 := by
  have := K.isIso_homologyπ 0 0 (by simp) (K.shape _ _ (by simp))
  let z := K.cyclesMk (i := 0) a 1 (by simp) ha
  have he : z = 0 := (ModuleCat.mono_iff_injective (K.homologyπ 0)).mp inferInstance
    (hz.trans (map_zero _).symm)
  exact (K.i_cyclesMk _ _ _ _).symm.trans
    ((congrArg (K.iCycles 0) he).trans (map_zero _))

theorem toCech_injective (h : ConnectedIntersections U) (G : Type u) [AddCommGroup G]
    (n : ℕ) : Function.Injective (toCech U G n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨a,rfl⟩ := (boundaries U G n).mkQ_surjective z
  change cl _ (closed a) = 0 → Submodule.Quotient.mk a = (0 : Cohomology (sets U) G n)
  intro hz
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  cases n with
  | zero =>
    have he : toSections U G 0 a.val = 0 := zeroClass (K := complex (GX X G).obj U)
      (toSections U G 0 a.val) (by have hh := closed a; unfold d at hh; rw [coboundary_eq] at hh; exact hh) hz
    exact show a = 0 from Subtype.ext (toSections_injective U G 0 (he.trans (map_zero _).symm))
  | succ n =>
    obtain ⟨b,hb⟩ := (cl_zero_iff _ (closed a)).mp hz
    obtain ⟨c,rfl⟩ := toSections_surjective h G n b
    exact ⟨c,Subtype.ext (toSections_injective U G (n+1) ((toSections_d c).trans hb))⟩

theorem toCech_surjective (h : ConnectedIntersections U) (G : Type u) [AddCommGroup G]
    (n : ℕ) : Function.Surjective (toCech U G n) := by
  intro z
  obtain ⟨b,hb,rfl⟩ := cl_surj z
  obtain ⟨a,rfl⟩ := toSections_surjective h G n b
  have ha : differential (sets U) G n a = 0 :=
    toSections_injective U G (n+1) ((toSections_d a).trans (hb.trans (map_zero _).symm))
  exact ⟨Submodule.Quotient.mk (show cycles U G n from ⟨a,ha⟩),rfl⟩

def nerveEquiv (h : ConnectedIntersections U) (G : Type u) [AddCommGroup G] (n : ℕ) :
    Cohomology (sets U) G n ≃ₗ[ℤ] Hc (GX X G) U n :=
  LinearEquiv.ofBijective (toCech U G n) ⟨toCech_injective h G n,toCech_surjective h G n⟩

theorem toCech_coefficient (f : F →ₗ[ℤ] G) (x : Cohomology (sets U) F n) :
    toCech U G n (coefficientCohomology (sets U) f n x) =
      hm U (coefficient X f) n (toCech U F n x) := by
  obtain ⟨a,rfl⟩ := (boundaries U F n).mkQ_surjective x
  exact (cl_cm (coefficient X f) _ (closed a)).symm

end ANNS.ChapterII.OrderedCech.TopologicalComparison
