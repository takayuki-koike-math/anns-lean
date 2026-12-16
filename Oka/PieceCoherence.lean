module

public import Oka.PieceScalars

/-! Coherence for the direct image of the structure sheaf of a stage and of arbitrary coherent modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Piece
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable (P : Piece A) {Y Z : Opens P.D}


open SiteSections FiniteMap
variable (H : IsStein A)

abbrev algebra := push (P.scalarMap H) (SheafOfModules.unit P.source)

def value (x : P.dom Y) : Transfer.Sec (P.algebra H) Y →+ ℂ :=
  (A.ev x).toAddMonoidHom

theorem value_smul (x : P.dom Y) (a : Cartan.Sec.RingOn Y)
    (c : Transfer.Sec (P.algebra H) Y) :
    P.value H x (a • c) = sectionValue (P.atY x) a * P.value H x c := by
  change A.ev x (P.pull H Y a * (show Coeff A.R (P.dom Y) from c)) = _
  rw [map_mul,P.ev_pull]
  rfl

theorem value_res (i : Y ⟶ Z) (x : P.dom Y) (c : Transfer.Sec (P.algebra H) Z) :
    P.value H x (SiteSections.res (P.algebra H) i c) =
      P.value H ⟨x.val,P.dom_mono i.le x.property⟩ c :=
  A.res (P.dom_mono i.le) x (ringUp (P.scalarMap H) Z c)

theorem value_ext {c d : Transfer.Sec (P.algebra H) Y}
    (he : ∀ x : P.dom Y, P.value H x c = P.value H x d) : c = d :=
  (ringUp (P.scalarMap H) Y).injective (A.ext he)

theorem algebra_finite : (P.algebra H).IsFiniteType := by
  apply isFiniteType_of_generators
  intro p
  let U : Opens P.D := ⊤
  let s : Unit → Transfer.Sec (P.algebra H) U :=
    fun _ => (ringUp (P.scalarMap H) U).symm 1
  suffices hspan : ∀ (W : Over U) (t : Transfer.Sec (P.algebra H) W.left) (q : P.D), q ∈ W.left →
      ∃ (T : Over U) (j : T ⟶ W), q ∈ T.left ∧
        SiteSections.res (P.algebra H) j.left t ∈ Submodule.span (P.baseRing.obj.obj (op T.left))
          (Set.range (fun i => SiteSections.res (P.algebra H) T.hom (s i))) from
    ⟨U,trivial,generatingSections_over_of_locally_span (P.algebra H) U s hspan,
      { finite := inferInstanceAs (Finite Unit) }⟩
  intro W t q hq
  obtain ⟨g,hg,he⟩ := P.lift_scalar (Y := W.left) (ringUp (P.scalarMap H) W.left t)
    (mem_region.mpr hq)
  obtain ⟨N,hn,ho,hqN⟩ := mem_nhds_iff.mp (hg.eventually_analyticAt.and he)
  let V : Opens P.D := W.left ⊓ ⟨Subtype.val ⁻¹' N, ho.preimage continuous_subtypeVal⟩
  let T : Over U := Over.mk (homOfLE (show V ≤ U from inf_le_left.trans W.hom.le))
  let j : T ⟶ W := Over.homMk (homOfLE inf_le_left)
  let a : Cartan.Sec.RingOn V := Cartan.Sec.ofHol g (by
    rintro _ ⟨r,hr,rfl⟩
    exact (hn hr.2).1)
  refine ⟨T,j,⟨hq,hqN⟩,?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨fun _ => a,?_⟩
  apply P.value_ext
  intro x
  rw [Fintype.sum_unique,value_smul,value_res,value_res]
  have h1 (r : P.dom U) : P.value H r (s ()) = 1 := map_one (A.ev r)
  rw [h1,mul_one]
  exact ((hn (P.atY x).property.2).2 ⟨x.val,P.dom_mono j.left.le x.property⟩ rfl).symm

theorem algebra_kernel (U : Opens P.D) (n : ℕ)
    (φ : SheafOfModules.free (R := P.baseRing.over U) (Fin n) ⟶ (P.algebra H).over U) :
    (kernel φ).IsFiniteType := by
  let g (i : Fin n) : Transfer.Sec (P.algebra H) U :=
    φ.val.app (op (sliceTop U)) (freeBasisSection (P.baseRing.over U) (sliceTop U) i)
  let f := fun i => P.representative (Y := U) (ringUp (P.scalarMap H) U (g i))
  apply kernel_of_generated P.D U φ (Along id P.Zset (LinearTest f))
  · intro W x
    have hφ (r : P.dom W.left) :
        P.value H r (φ.val.app (op W) x) =
          ∑ i, f i (P.f r) * sectionValue (P.atY r)
            (freeCoordinate (P.baseRing.over U) W i x) := by
      rw [freeHom_apply (P.baseRing.over U)]
      change P.value H r (∑ i, freeCoordinate (P.baseRing.over U) W i x •
        (show Transfer.Sec (P.algebra H) W.left from
          φ.val.app (op W) (freeBasisSection (P.baseRing.over U) W i))) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have e := freeHom_basis_res (P.baseRing.over U) ((P.algebra H).over U) φ
        (Over.homMk W.hom : W ⟶ sliceTop U) i
      rw [value_smul,← e,mul_comm]
      refine congrArg (· * sectionValue (P.atY r) (freeCoordinate (P.baseRing.over U) W i x)) ?_
      change P.value H r (SiteSections.res (P.algebra H) W.hom (g i)) = _
      rw [value_res]
      exact (P.rep_eq (Y := U) (ringUp (P.scalarMap H) U (g i)) ⟨r.val,P.dom_mono W.hom.le r.property⟩).symm
    constructor
    · rintro he r _ ⟨z,hz,rfl⟩ ez
      change P.f z = r.val.val at ez
      let t : P.dom W.left := ⟨z,(P.mem _).mpr ⟨hz,by rw [ez]; exact mem_region.mpr r.property⟩⟩
      have et : P.atY t = r := Subtype.ext (Subtype.ext ez)
      have h := hφ t
      rw [he,map_zero,et] at h
      exact h.symm
    · intro he
      apply P.value_ext
      intro r
      rw [map_zero]
      exact (hφ r).trans (he (P.atY r) _ ⟨r,P.dom_le _ r.property,rfl⟩ rfl)
  · intro p
    have hs : Concentrated id P.Zset p.val.val p.val.val := by
      intro B hB
      filter_upwards [hB] with w hw y hy
      rwa [show y = w from hy.2]
    refine (local_relations hs rfl (P.analytic _ p.val.property) analyticAt_id f ?_).generated
    intro i
    obtain ⟨g,hg,he⟩ := P.rep_regular (Y := U) (ringUp (P.scalarMap H) U (g i))
      (mem_region.mpr p.property)
    exact ⟨g,hg,he.mono fun _ h hz => (h hz).symm⟩

theorem algebra_coherent : Coherent P.baseRing (P.algebra H) :=
  ⟨P.algebra_finite H,P.algebra_kernel H⟩

theorem coherent [T2Space X] {M : SheafOfModules.{0} A.R} (h : Coherent A.R M) :
    Coherent P.baseRing (P.pushed H M) :=
  push_coherent (P.scalarMap H) P.finiteOver (P.algebra_coherent H) (Open.coherent P.outer h)

include H in
theorem vanish [T2Space X] {M : SheafOfModules.{0} A.R} (h : Coherent A.R M) (n : ℕ) :
    Subsingleton (((Open.ab P.outer).obj ((SheafOfModules.toSheaf _).obj M)).H (n+1)) := by
  apply finite_vanish P.finiteOver n
  have hv := polydisc_theoremB (P.coherent H h) (Nat.succ_pos n)
  exact hv

end Oka.Stein.Piece
