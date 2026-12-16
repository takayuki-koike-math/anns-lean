module

public import Oka.CoherentExtensions
public import Oka.OpenResolution
public import Mathlib.Algebra.Homology.HomologySequence

/-! Coherence in the middle of an exact five term sequence. This also works after restricting the long cohomology sequence to an open subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}
variable {A B D E : SheafOfModules.{0} R}
open Stein.Open Locality


theorem coherent_five {a : A ⟶ B} {b : B ⟶ M} {c : M ⟶ D} {d : D ⟶ E}
    {h : a ≫ b = 0} {i : b ≫ c = 0} {j : c ≫ d = 0}
    (e : (ShortComplex.mk _ _ h).Exact) (f : (ShortComplex.mk _ _ i).Exact)
    (g : (ShortComplex.mk _ _ j).Exact) (ha : A.IsFiniteType)
    (hb : Coherent R B) (hd : Coherent R D) (he : Coherent R E) : Coherent R M := by
  let x := cokernel.desc a b h
  let y := kernel.lift d c j
  have hx : Mono x := e.mono_cokernelDesc
  have hy : Epi y := g.epi_kernelLift
  have hz : x ≫ y = 0 := by
    rw [← cancel_epi (cokernel.π a),← cancel_mono (kernel.ι d)]
    simp [x,y,i]
  let T := ShortComplex.mk x y hz
  have ht : T.Exact := by
    apply (Transfer.exact_iff _).mpr
    intro U t hu p hp
    change action y U t = 0 at hu
    have hc : action c U t = 0 := by
      rw [← show y ≫ kernel.ι d = c from kernel.lift_ι _ _ _,← action_comp,hu,map_zero]
    obtain ⟨V,k,hv,s,hs⟩ := (Transfer.exact_iff _).mp f U t hc p hp
    refine ⟨V,k,hv,action (cokernel.π a) V s,?_⟩
    change action x V _ = _
    rw [action_comp,show cokernel.π a ≫ x = b from cokernel.π_desc _ _ _]
    exact hs
  exact coherent_extension (C := T) (ShortComplex.ShortExact.mk' ht hx hy)
    (cokernel_coherent a ha hb) (kernel_coherent d hd he)

theorem coherent_long {C : ShortComplex (CochainComplex (SheafOfModules.{0} R) ℕ)}
    (h : C.ShortExact) (U : Opens Y) (q : ℕ)
    (ha : (restrict U (C.X₃.homology q)).IsFiniteType)
    (hb : Coherent _ (restrict U (C.X₁.homology (q+1))))
    (hd : Coherent _ (restrict U (C.X₃.homology (q+1))))
    (he : Coherent _ (restrict U (C.X₁.homology (q+2)))) :
    Coherent _ (restrict U (C.X₂.homology (q+1))) := by
  exact coherent_five (exact_restrict U _ (h.homology_exact₁ q (q+1) rfl))
    (exact_restrict U _ (h.homology_exact₂ (q+1)))
    (exact_restrict U _ (h.homology_exact₃ (q+1) (q+2) rfl)) ha hb hd he

end Oka.Grauert
