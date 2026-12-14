module

public import ANNS.ChapterI.TriangleBoundaryAlgebra
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # The chain complex and all homology degrees in ANNS I.7.19

The two nonzero chain groups have the three indicated vertices and oriented
edges as bases. This module computes mathlib's categorical homology of that
chain complex, including vanishing in every degree at least two.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits

namespace ANNS.TriangleBoundary

def chainObject : ℕ → ModuleCat ℤ
  | 0 => ModuleCat.of ℤ Chains
  | 1 => ModuleCat.of ℤ Chains
  | _+2 => ModuleCat.of ℤ PUnit

def differential : ∀ n, chainObject (n+1) ⟶ chainObject n
  | 0 => ModuleCat.ofHom boundary
  | _+1 => 0

theorem differential_sq (n : ℕ) : differential (n+1) ≫ differential n = 0 := by
  simp [differential]

def chainComplex : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of chainObject differential differential_sq

theorem chainComplex_boundary : chainComplex.d 1 0 = ModuleCat.ofHom boundary := by
  simp [chainComplex,ChainComplex.of.d,differential]

def zeroShortComplex : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom boundary) (0 : ModuleCat.of ℤ Chains ⟶ ModuleCat.of ℤ Chains)
    (by simp)

def oneShortComplex : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk (0 : ModuleCat.of ℤ PUnit ⟶ ModuleCat.of ℤ Chains) (ModuleCat.ofHom boundary)
    (by simp)

def scZeroIso : chainComplex.sc' 1 0 0 ≅ zeroShortComplex := by
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · simp [chainComplex,zeroShortComplex,ChainComplex.of.d,differential]
  · simp [chainComplex,zeroShortComplex,ChainComplex.of.d]

def scOneIso : chainComplex.sc' 2 1 0 ≅ oneShortComplex := by
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · simp [chainComplex,oneShortComplex,ChainComplex.of.d,differential]
  · simp [chainComplex,oneShortComplex,ChainComplex.of.d,differential]

/-- The actual H_0 of the displayed simplicial chain complex is Z. -/
def chainHomologyZeroIso : chainComplex.homology 0 ≅ ModuleCat.of ℤ ℤ :=
  chainComplex.homologyIsoSc' 1 0 0 (by simp) (by simp) ≪≫
    (ShortComplex.homologyMapIso scZeroIso) ≪≫
    zeroShortComplex.asIsoHomologyι rfl ≪≫ zeroShortComplex.moduleCatOpcyclesIso ≪≫
      homologyZeroEquiv.toModuleIso

/-- The actual H_1 of the displayed simplicial chain complex is Z. -/
def chainHomologyOneIso : chainComplex.homology 1 ≅ ModuleCat.of ℤ ℤ :=
  chainComplex.homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    (ShortComplex.homologyMapIso scOneIso) ≪≫
    (oneShortComplex.asIsoHomologyπ rfl).symm ≪≫ oneShortComplex.moduleCatCyclesIso ≪≫
      cycleEquiv.toModuleIso

/-- Every higher homology group vanishes, not only H_2. -/
theorem chainHomology_isZero (q : ℕ) (hq : 2 ≤ q) : IsZero (chainComplex.homology q) := by
  apply (chainComplex.sc q).isZero_homology_of_isZero_X₂
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hq
  change IsZero (chainObject (2+r))
  rw [Nat.add_comm]
  change IsZero (ModuleCat.of ℤ PUnit)
  exact ModuleCat.isZero_of_subsingleton _

end ANNS.TriangleBoundary
