module

public import Oka.AnalyticSpaceOpenSpace

/-! Nilpotent generators survive simultaneously on every smaller open subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Locality Stein.Open


namespace OpenPart
variable {W X Y Z : AnalyticSpace}
variable (U : Opens X)

variable {P : Opens X}
def globalSection (u : U ≤ P) (s : Coeff X.R P) : Coeff (space U).R ⊤ :=
  ρ X.R ((up_le U).trans u) s

theorem globalSection_germ (u : U ≤ P) (s : Coeff X.R P) (x : U) :
    fromOpen X.R U x (global (space U).R x (globalSection U u s)) =
      germ X.R (u x.property) s :=
  (fromOpen_germ X.R U x (V := ⊤) trivial (ρ X.R ((up_le U).trans u) s)).trans
    (StalkRing.restrict _ _ _ _)

theorem fromOpen_reduce (x : U) (s : (space U).LocalRing x) :
    fromOpen X.A.R U x (reduce (space U).T x s) = reduce X.T x.val (fromOpen X.R U x s) := by
  obtain ⟨V,_,h,t,rfl⟩ := StalkRing.repr s (show x ∈ (⊤ : Opens U) from trivial)
  exact (congrArg (fromOpen X.A.R U x) (reduce_germ (space U).T h t)).trans
    ((fromOpen_germ X.A.R U x h (X.T.map (up U V) t)).trans
      ((reduce_germ X.T ((up_mem U x).mpr h) t).symm.trans
        (congrArg (reduce X.T x.val) (fromOpen_germ X.R U x h t)).symm))

def NilGenerators {I : Type} (a : I → Coeff X.R U) : Prop :=
  ∀ x : U, RingHom.ker (reduce X.T x.val) =
    Ideal.span (Set.range (fun i => germ X.R x.property (a i)))

theorem nil_near (x : X) :
    ∃ U : Opens X, x ∈ U ∧ ∃ (I : Type) (_ : Fintype I) (a : I → Coeff X.R U),
      NilGenerators U a := by
  obtain ⟨V,h,I,fI,a,ha,g⟩ := X.T.finite x
  refine ⟨V,h,I,fI,a,fun p => le_antisymm ?_ (Ideal.span_le.mpr ?_)⟩
  · intro s hs
    obtain ⟨W,i,k,t,ht,rfl⟩ := repr_kernel X.T hs p.property
    obtain ⟨T,j,z,c,r⟩ := g i t ht p.val k
    apply Ideal.mem_span_range_iff_exists_fun.mpr
    refine ⟨fun i => germ X.R z (c i),?_⟩
    have e := congrArg (germ X.R z) r
    simp only [map_sum,map_mul,StalkRing.restrict] at e
    exact e
  rintro _ ⟨i,rfl⟩
  exact (reduce_germ X.T p.property (a i)).trans
    ((congrArg (germ X.A.R p.property) (ha i)).trans (map_zero _))

theorem nil_sub {I : Type} [Fintype I] {a : I → Coeff X.R P} (u : U ≤ P)
    (h : NilGenerators P a) (x : U) :
    RingHom.ker (reduce (space U).T x) =
      Ideal.span (Set.range (fun i => global (space U).R x (globalSection U u (a i)))) := by
  let e := fromOpen X.R U x
  ext s
  rw [RingHom.mem_ker,← (fromOpen X.A.R U x).injective.eq_iff,map_zero,fromOpen_reduce,
    ← RingHom.mem_ker,h ⟨x.val,u x.property⟩,Ideal.mem_span_range_iff_exists_fun,
    Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,r⟩
    refine ⟨fun i => e.symm (c i),e.injective ?_⟩
    simp only [map_sum,map_mul,RingEquiv.apply_symm_apply]
    simpa only [e,globalSection_germ] using r
  rintro ⟨c,r⟩
  refine ⟨fun i => e (c i),?_⟩
  simpa only [e,map_sum,map_mul,globalSection_germ] using congrArg e r
end OpenPart
end Oka.Grauert.AnalyticSpace
