module

public import ANNS.ChapterI.TorsionFreeHom
public import ANNS.ChapterI.TorsionEquivalences
public import ANNS.ChapterI.FinitelyGeneratedExt

/-! # The exact-sequence torsion argument in Appendix I.7.23

For an exact sequence with injective first map and torsion-free last term,
the first map induces an isomorphism on torsion submodules. The final
specialization uses the already proved computation of actual derived Ext.
The universal-coefficient sequence itself is not assumed or fabricated.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Abelian

namespace ANNS.ExactSequenceTorsion

variable {R A B C : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]

def map (f : A →ₗ[R] B) : Submodule.torsion R A →ₗ[R] Submodule.torsion R B where
  toFun x := ⟨f x,by
    obtain ⟨r,hr⟩ := x.2
    refine ⟨r,?_⟩
    change (r : R) • f x.1 = 0
    change (r : R) • x.1 = 0 at hr
    rw [← f.map_smul,hr,map_zero]⟩
  map_add' x y := Subtype.ext (f.map_add x y)
  map_smul' r x := Subtype.ext (f.map_smul r x)

def equivalenceOfExact (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hfg : f.range = g.ker) [Module.IsTorsionFree R C] :
    Submodule.torsion R A ≃ₗ[R] Submodule.torsion R B :=
  LinearEquiv.ofBijective (map f) ⟨fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)),by
    intro b
    have hb : b.1 ∈ g.ker := TorsionFreeHom.torsion_le_ker g b.2
    rw [← hfg] at hb
    obtain ⟨a,ha⟩ := hb
    have hat : a ∈ Submodule.torsion R A := by
      obtain ⟨r,hr⟩ := b.2
      refine ⟨r,hf ?_⟩
      change f ((r : R) • a) = f 0
      change (r : R) • b.1 = 0 at hr
      rw [f.map_smul,ha,hr,map_zero]
    exact ⟨⟨a,hat⟩,Subtype.ext ha⟩⟩

/-- The torsion submodule is itself entirely torsion. -/
def torsionTorsionEquiv :
    Submodule.torsion R (Submodule.torsion R A) ≃ₗ[R] Submodule.torsion R A :=
  LinearEquiv.ofBijective (Submodule.torsion R (Submodule.torsion R A)).subtype
    ⟨Subtype.val_injective,fun a ↦ ⟨⟨a,by
      rw [Submodule.torsion_torsion_eq_top]
      trivial⟩,rfl⟩⟩

/-- Once a kernel is identified with torsion of A, exactness identifies torsion of B. -/
def torsionEquivOfKernel (e : A ≃ₗ[R] Submodule.torsion R C)
    {D : Type*} [AddCommGroup D] [Module R D] [Module.IsTorsionFree R D]
    (f : A →ₗ[R] B) (g : B →ₗ[R] D) (hf : Function.Injective f)
    (hfg : f.range = g.ker) : Submodule.torsion R B ≃ₗ[R] Submodule.torsion R C :=
  (equivalenceOfExact f g hf hfg).symm.trans
    ((TorsionEquivalences.congr e).trans torsionTorsionEquiv)

end ANNS.ExactSequenceTorsion

namespace ANNS.ExactSequenceTorsion

/-- The Appendix I.7.23 conclusion for an explicitly supplied exact sequence
whose first term is mathlib's actual derived Ext. The remaining topological
task is to construct this exact sequence for integral singular cohomology. -/
theorem extKernelTorsionEquiv (A B C : Type) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module.Finite ℤ A] [Module.IsTorsionFree ℤ C]
    (f : Ext (ModuleCat.of ℤ A) (ModuleCat.of ℤ ℤ) 1 →ₗ[ℤ] B)
    (g : B →ₗ[ℤ] C) (hf : Function.Injective f) (hfg : f.range = g.ker) :
    Nonempty (Submodule.torsion ℤ B ≃ₗ[ℤ] Submodule.torsion ℤ A) := by
  obtain ⟨e⟩ := ChapterI.miniExercise_5_6 A
  exact ⟨torsionEquivOfKernel e.toIntLinearEquiv f g hf hfg⟩

end ANNS.ExactSequenceTorsion
