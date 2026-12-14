module

public import ANNS.ChapterI.FiberProductEquiv

/-! # I.8.7. Smooth inverse of the trivialization and projection compatibility. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.Ehresmann

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
variable {f : M → N}

variable {A Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace Z] [ChartedSpace A Z] [IsManifold 𝓘(ℝ,A) ∞ Z]

local notation "I₀" => 𝓘(ℝ,A)
local notation "P₀" => (ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,A))

attribute [local instance] productCharts

namespace Region

variable {r : M → Z} {q : N} (R : Region E (F × A) q f r) (hp : IsProperMap f)
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ A]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] [IsManifold 𝓘(ℝ,A) ∞ Z]

theorem inverse : ContMDiff P₀ J ∞ (R.equiv hp).symm := by
  apply (ContMDiff.subtypeVal_comp_iff (domain hp R.base) _).mp
  let a (z : ↥R.base × Z) := (z.1.val,z.2)
  have ha : ContMDiff P₀ P₀ ∞ a := (contMDiff_subtypeVal.comp contMDiff_fst).prodMk contMDiff_snd
  have hr (z : ↥R.base × Z) : let x := ((R.equiv hp).symm z).val
                              (f x,r x)=a z :=
    congrArg a ((R.equiv hp).apply_symm_apply z)
  intro z
  obtain ⟨g,hg,he⟩ := (R.good _ ((R.equiv hp).symm z).property).right
  rw [modelWithCornersSelf_prod,hr] at hg
  rw [hr] at he
  apply (hg.comp z (ha z)).congr_of_eventuallyEq
  filter_upwards [(ha z).continuousAt.eventually he] with y hy
  have h : (f (g (a y)),r (g (a y)))=a y := hy
  have hv : f (g (a y)) ∈ R.base := by
    rw [show f (g (a y))=y.1.val from congrArg Prod.fst h]
    exact y.1.property
  exact R.inj ((R.equiv hp).symm y).property hv ((hr y).trans h.symm)

def diffeo : Diffeomorph J P₀ ↥(domain hp R.base) (↥R.base × Z) ∞ where
  toEquiv := R.equiv hp
  contMDiff_toFun := R.forward hp
  contMDiff_invFun := R.inverse hp

theorem commutes (x : domain hp R.base) : (R.diffeo hp x).1.val=f x.val := rfl

end Region

end ANNS.Ehresmann
