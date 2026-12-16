module

public import Oka.SectionCalculus

/-! Equivalence between local generation of relations and a finite-type categorical kernel. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Transfer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open AnalyticSheaf SiteSections
variable {Y : Type} [TopologicalSpace Y] {R : TopCat.Sheaf RingCat (TopCat.of Y)}
variable {U V W T : Opens Y} {I L K : Type}

variable (M : SheafOfModules R) (U : Opens Y) [Fintype I] [DecidableEq I]
variable (φ : SheafOfModules.free (R := R.over U) I ⟶ M.over U)

def cols (i : I) : Sec M U :=
  φ.val.app (op (sliceTop U)) (freeBasisSection (R.over U) _ i)

omit [Fintype I] [DecidableEq I] in
theorem cols_eq (W : Over U) (i : I) :
    rst M W.hom.le (cols M U φ i) = (show Sec M W.left from
      φ.val.app (op W) (freeBasisSection (R.over U) W i)) :=
  freeHom_basis_res _ _ φ (Over.homMk W.hom : W ⟶ sliceTop U) i

theorem kernel_eq (W : Over U) (x : (SheafOfModules.free (R := R.over U) I).val.obj (op W)) :
    φ.val.app (op W) x = 0 ↔ Equation M (cols M U φ) W.hom.le
      (fun i => freeCoordinate (R.over U) W i x) := by
  unfold Equation
  rw [freeHom_apply]
  simp only [cols_eq]

theorem coords_eq (W : Over U) (a : I → Coeff R W.left) :
    φ.val.app (op W) (freeVector (R.over U) W a) = 0 ↔ Equation M (cols M U φ) W.hom.le a := by
  rw [kernel_eq]
  simp only [freeCoordinate_vector]

theorem solved_of_kernel (h : (kernel φ).IsFiniteType) (p : Y) (hp : p ∈ U) :
    Solved R U p I (fun i => Equation M (cols M U φ) i) := by
  obtain ⟨V,hV,L,fl,s,hs⟩ := getOverSections (kernel φ) h p hp
  let G (l : L) (i : I) : Coeff R V.left :=
    freeCoordinate (R.over U) V i (kernelInclusion φ V (s l))
  refine ⟨V.left,V.hom.le,hV,L,fl,G,fun l => (kernel_eq M U φ V _).mp
    (kernelInclusion_condition φ V (s l)),?_⟩
  intro W j a ha q hq
  let D : Over U := Over.mk (homOfLE (j.trans V.hom.le))
  let B : Over V := Over.mk (Over.homMk (homOfLE j) : D ⟶ V)
  obtain ⟨t,ht⟩ := exists_kernelSection φ B.left (freeVector (R.over U) B.left a)
    ((coords_eq M U φ B.left a).mpr ha)
  obtain ⟨T,f,hqT,b,hb⟩ := hs B t q hq
  refine ⟨T.left.left,f.left.left.le,hqT,b,?_⟩
  intro i
  have he := congrArg (kernelInclusion φ T.left) hb
  rw [map_sum,kernelInclusion_res,ht] at he
  have he' := congrArg (fun x => freeCoordinate (R.over U) T.left i x) he
  dsimp only [freeCoordinate] at he'
  rw [map_sum] at he'
  have term (l : L) : freeCoordinate (R.over U) T.left i
      (kernelInclusion φ T.left (b l • res (kernel φ) T.hom (s l))) =
      b l * ρ R (f.left.left.le.trans j) (G l i) := by
    rw [map_smul]
    unfold freeCoordinate
    rw [map_smul,kernelInclusion_res]
    exact congrArg (fun z : Coeff R T.left.left => b l * z)
      (freeCoordinate_res (R.over U) T.hom i (kernelInclusion φ V (s l)))
  simp only [← term]
  refine he'.trans ?_
  refine (freeCoordinate_res (R.over U) f.left i (freeVector (R.over U) B.left a)).trans ?_
  exact congrArg (ρ R f.left.left.le) (freeCoordinate_vector (R.over U) B.left a i)

theorem kernel_of_solved (h : ∀ p ∈ U,
    Solved R U p I (fun i => Equation M (cols M U φ) i)) :
    (kernel φ).IsFiniteType := by
  apply isFiniteType_over_of_generators
  intro p hp
  obtain ⟨V,j,hpV,L,fl,G,hG,hgen⟩ := h p hp
  let D : Over U := Over.mk (homOfLE j)
  choose s hs using fun l => exists_kernelSection φ D (freeVector (R.over U) D (G l))
    ((coords_eq M U φ D (G l)).mpr (hG l))
  suffices hspan : ∀ (W : Over D) (t : (kernel φ).val.obj (op W.left)) (q : Y), q ∈ W.left.left →
      ∃ (T : Over D) (f : T ⟶ W), q ∈ T.left.left ∧
        res (kernel φ) f.left t ∈ Submodule.span ((R.over U).obj.obj (op T.left))
          (Set.range (fun l => res (kernel φ) T.hom (s l))) from
    ⟨D,hpV,overGeneratingSections_of_locally_span (kernel φ) D s hspan,
      { finite := inferInstanceAs (Finite L) }⟩
  intro W t q hq
  let x := kernelInclusion φ W.left t
  let a (i : I) := freeCoordinate (R.over U) W.left i x
  obtain ⟨A,k,hqA,b,hb⟩ := hgen W.left.left W.hom.left.le a
    ((kernel_eq M U φ W.left x).mp (kernelInclusion_condition φ W.left t)) q hq
  let T' : Over U := Over.mk (homOfLE (k.trans W.left.hom.le))
  let T : Over D := Over.mk (Over.homMk (homOfLE (k.trans W.hom.left.le)) : T' ⟶ D)
  let f : T ⟶ W := Over.homMk (Over.homMk (homOfLE k))
  refine ⟨T,f,hqA,(Submodule.mem_span_range_iff_exists_fun _).mpr ⟨b,?_⟩⟩
  apply kernelInclusion_injective φ T.left
  rw [map_sum,kernelInclusion_res]
  apply free_section_ext (R.over U) T.left
  intro i
  rw [freeCoordinate_res]
  unfold freeCoordinate
  rw [map_sum]
  refine Eq.trans ?_ (hb i)
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul,map_smul,kernelInclusion_res,hs]
  refine congrArg (fun z : Coeff R A => b l * z) ?_
  refine (freeCoordinate_res (R.over U) T.hom i (freeVector (R.over U) D (G l))).trans ?_
  exact congrArg (ρ R (k.trans W.hom.left.le)) (freeCoordinate_vector (R.over U) D (G l) i)

omit [Fintype I] [DecidableEq I] in
theorem solved_fin (h : Coherent R M) {n : ℕ} (s : Fin n → Sec M U)
    (p : Y) (hp : p ∈ U) : Solved R U p (Fin n) (fun i => Equation M s i) := by
  let t := fun l => sectionOver M U (s l)
  let φ := (M.over U).freeHomEquiv.symm t
  have he : cols M U φ = s := by
    funext i
    have e := congrArg (fun a : (M.over U).sections => a.val (op (sliceTop U)))
      (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection t i)
    refine Eq.trans ?_ (rst_id M (s i))
    unfold cols
    rw [← freeSection_eq_basis]
    exact e
  rw [← he]
  exact solved_of_kernel M U φ (h.2 U n φ) p hp

omit [DecidableEq I] in
theorem solved (h : Coherent R M) (s : I → Sec M U)
    (p : Y) (hp : p ∈ U) : Solved R U p I (fun i => Equation M s i) := by
  let e := Fintype.equivFin I
  obtain ⟨V,i,hV,L,fl,G,hG,hgen⟩ := solved_fin M U h (s ∘ e.symm) p hp
  refine ⟨V,i,hV,L,fl,fun l k => G l (e k),?_,?_⟩
  · intro l
    unfold Equation
    rw [← e.symm.sum_comp (fun k => G l (e k) • rst M i (s k))]
    simpa only [e.apply_symm_apply, Equation, Function.comp_apply] using hG l
  · intro W j a ha q hq
    have he : Equation M (s ∘ e.symm) (j.trans i) (a ∘ e.symm) :=
      (e.symm.sum_comp (fun k => a k • rst M (j.trans i) (s k))).trans ha
    obtain ⟨T,k,hqT,b,hb⟩ := hgen W j _ he q hq
    exact ⟨T,k,hqT,b,fun u => by simpa using hb (e u)⟩

end Oka.Transfer
