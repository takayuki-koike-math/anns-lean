module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The natural dual-homology map in ANNS I.5.7–9

Both homologies are the actual kernel/image quotients. The map evaluates a
dual cocycle on a cycle and is proved well-defined on both quotient spaces.
-/

@[expose] public section

namespace ANNS.DualHomology

variable {R A B C M : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M]
variable (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hfg : g.comp f = 0)

/-- The boundary map with codomain restricted to cycles. -/
def toCycles : A →ₗ[R] g.ker :=
  f.codRestrict g.ker (fun a => show g (f a) = 0 from congr($hfg a))

/-- The kernel/image quotient of the original sequence. -/
abbrev Homology := g.ker ⧸ (toCycles f g hfg).range

/-- Precomposition by a linear map, itself as a linear map. -/
def precomp {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (u : X →ₗ[R] Y) : (Y →ₗ[R] M) →ₗ[R] (X →ₗ[R] M) where
  toFun v := v.comp u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dual boundaries regarded as dual cycles. -/
def dualToCycles : (C →ₗ[R] M) →ₗ[R] (precomp (M := M) f).ker :=
  (precomp g).codRestrict _ (by
    intro u
    apply LinearMap.ext
    intro a
    change u (g (f a)) = 0
    rw [show g (f a) = 0 from congr($hfg a), map_zero])

/-- The kernel/image quotient of the dual sequence. -/
abbrev Dual := (precomp (M := M) f).ker ⧸ (dualToCycles (M := M) f g hfg).range

/-- A dual cocycle descends to a functional on the original homology. -/
def pairing : (precomp (M := M) f).ker →ₗ[R] (Homology f g hfg →ₗ[R] M) where
  toFun u := (toCycles f g hfg).range.liftQ (u.1.comp g.ker.subtype) (by
    rintro _ ⟨a, rfl⟩
    exact congr($(u.2) a))
  map_add' u v := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := (toCycles f g hfg).range.mkQ_surjective x
    rfl
  map_smul' r u := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := (toCycles f g hfg).range.mkQ_surjective x
    rfl

/-- Dual boundaries vanish on original homology. -/
theorem dualBoundaries_le_ker_pairing :
    (dualToCycles (M := M) f g hfg).range ≤ (pairing (M := M) f g hfg).ker := by
  rintro _ ⟨u, rfl⟩
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := (toCycles f g hfg).range.mkQ_surjective x
  change u (g x.1) = 0
  rw [show g x.1 = 0 from x.2, map_zero]

/-- The natural map `H(dual sequence) → Hom(H(original sequence), M)` of I.5.7. -/
def iota : Dual (M := M) f g hfg →ₗ[R] (Homology f g hfg →ₗ[R] M) :=
  (dualToCycles f g hfg).range.liftQ (pairing f g hfg) (dualBoundaries_le_ker_pairing f g hfg)

/-- The map is exactly evaluation on cycle representatives. -/
theorem iota_mk_mk (u : (precomp (M := M) f).ker) (x : g.ker) :
    iota f g hfg (Submodule.Quotient.mk u) (Submodule.Quotient.mk x) = u.1 x.1 := rfl

/-- A map vanishing on `ker g` factors through the actual range of `g`. -/
noncomputable def factorOnRange (u : B →ₗ[R] M) (hu : g.ker ≤ u.ker) : g.range →ₗ[R] M :=
  (g.ker.liftQ u hu).comp g.quotKerEquivRange.symm.toLinearMap

/-- The range factorization has its prescribed value on every image element. -/
theorem factorOnRange_apply (u : B →ₗ[R] M) (hu : g.ker ≤ u.ker) (x : B) :
    factorOnRange g u hu (g.rangeRestrict x) = u x := by
  change (g.ker.liftQ u hu) (g.quotKerEquivRange.symm ⟨g x, _⟩) = u x
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- Postcomposition on the coefficient module sends dual cycles to dual cycles. -/
def mapDualCycles (k : M →ₗ[R] N) : (precomp (M := M) f).ker →ₗ[R] (precomp (M := N) f).ker where
  toFun u := ⟨k.comp u.1, by
    apply LinearMap.ext
    intro a
    change k (u.1 (f a)) = 0
    rw [show u.1 (f a) = 0 from congr($(u.2) a), map_zero]⟩
  map_add' u v := by apply Subtype.ext; apply LinearMap.ext; intro x; exact k.map_add _ _
  map_smul' r u := by apply Subtype.ext; apply LinearMap.ext; intro x; exact k.map_smul r _

/-- The induced map on dual homology for a map of coefficient modules. -/
def coefficientMap (k : M →ₗ[R] N) : Dual (M := M) f g hfg →ₗ[R] Dual (M := N) f g hfg :=
  (dualToCycles (M := M) f g hfg).range.liftQ
    ((dualToCycles (M := N) f g hfg).range.mkQ.comp (mapDualCycles f k)) (by
      rintro _ ⟨u, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨k.comp u, rfl⟩)

/-- Naturality of the comparison map in the coefficient module. -/
theorem iota_natural (k : M →ₗ[R] N) (z : Dual (M := M) f g hfg) :
    iota f g hfg (coefficientMap f g hfg k z) = k.comp (iota f g hfg z) := by
  obtain ⟨u, rfl⟩ := (dualToCycles (M := M) f g hfg).range.mkQ_surjective z
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := (toCycles f g hfg).range.mkQ_surjective x
  rfl

end ANNS.DualHomology
