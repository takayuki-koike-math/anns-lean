module

public import ANNS.ChapterIII.HolomorphicAlgebra

/-! # ANNS III.1, p.365. Closedness and completeness via the locally uniform limit theorem -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

namespace ANNS.ChapterIII.Holomorphic

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Set Filter
open scoped Topology ContDiff

variable {n : ℕ} {V : Opens (H n)}

local instance loc (V : Opens (H n)) : LocallyCompactSpace V := V.isOpen.locallyCompactSpace

theorem locally_uniform_iff {ι : Type*} {l : Filter ι} {F : ι → C(V,ℂ)} {f : C(V,ℂ)} :
    Tendsto F l (𝓝 f) ↔ TendstoLocallyUniformlyOn
      (fun j ↦ fill V (F j)) (fill V f) l (V : Set (H n)) := by
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
    tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  simp only [Function.comp_def,fill_apply]
  rfl

theorem compactAlgebra_closed (V : Opens (H n)) :
    IsClosed (compactAlgebra V : Set C(V,ℂ)) := by
  apply IsSeqClosed.isClosed
  intro u f h hlim
  have hd (j : ℕ) := (fill_analytic (V := V) (g := u j) |>.mp (h j)).differentiableOn
  exact fill_analytic.mpr (Polydisc.weierstrass V.isOpen hd (locally_uniform_iff.mp hlim)).1

instance compactAlgebra_complete (V : Opens (H n)) : CompleteSpace (AlgebraOn V) :=
  (compactAlgebra_closed V).completeSpace_coe

theorem compactAlgebra_metrizable (V : Opens (H n)) : MetrizableSpace (AlgebraOn V) := by
  exact (Topology.IsEmbedding.subtypeVal (p := fun f : C(V,ℂ) ↦ f ∈ compactAlgebra V)).metrizableSpace

theorem tendsto_iff {ι : Type*} {l : Filter ι} {F : ι → AlgebraOn V} {f : AlgebraOn V} :
    Tendsto F l (𝓝 f) ↔ TendstoLocallyUniformlyOn
      (fun j ↦ fill V (F j).val) (fill V f.val) l (V : Set (H n)) := by
  exact tendsto_subtype_rng.trans locally_uniform_iff

end ANNS.ChapterIII.Holomorphic
