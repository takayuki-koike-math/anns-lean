module

public import Oka.RestrictionImage

/-! Direct image along a closed induced subspace is exact in the abelian category of sheaves of modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q : Opens E} {p : E} {I : Type}

variable {K L : SheafOfModules.{0} (B.induced E).R}

theorem projection_natural (a : K ⟶ L) (p : E) (x : ComplexStalk.G c (push (map D E) K) p.val) :
    projection D c L p (ComplexStalk.morph c p.val ((direct (map D E)).map a) x) =
      ComplexStalk.morph (inducedScalars D c E) p a (projection D c K p x) := by
  obtain ⟨U,_,hp,s,rfl⟩ := ComplexStalk.repr x (show p.val ∈ (⊤ : Opens Y) from trivial)
  rw [projection,projection,ComplexStalk.morph_germ,evaluate_germ,evaluate_germ,ComplexStalk.morph_germ]
  rfl

variable (h : IsClosed E)
include c h

theorem direct_epi (a : K ⟶ L) [Epi a] : Epi ((direct (map D E)).map a) := by
  apply (FormalLifts.stalk_epi c _).2
  intro y x
  by_cases hy : y ∈ E
  · let p : E := ⟨y,hy⟩
    obtain ⟨v,hv⟩ := ComplexStalk.onto (inducedScalars D c E) p a (projection D c L p x)
    obtain ⟨w,rfl⟩ := (projection_bijective D c K p).2 v
    exact ⟨w,(projection_bijective D c L p).1 ((projection_natural D c a p w).trans hv)⟩
  · exact ⟨0,(map_zero _).trans (outside D c h _ y hy x).symm⟩

theorem direct_exact (C : ShortComplex (SheafOfModules.{0} (B.induced E).R))
    (t : C.ShortExact) : (C.map (direct (map D E))).ShortExact := by
  have := t.mono_f
  have := t.epi_g
  let _ := (adjunction D c E).isRightAdjoint
  refine ShortComplex.ShortExact.mk' ?_ ((direct (map D E)).map_mono C.f) (direct_epi D c h C.g)
  apply ShortComplex.exact_of_f_is_kernel
  exact KernelFork.mapIsLimit _ t.exact.fIsKernel (direct (map D E))

theorem exact : (direct (map D E)).PreservesHomology :=
  ((CategoryTheory.Functor.exact_tfae (direct (map D E))).out 1 3).mp (direct_exact D c h)
end Oka.Grauert.Restriction
