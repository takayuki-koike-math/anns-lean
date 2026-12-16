module

public import Oka.OpenResolution
public import Oka.CechDirectImage

/-! The sections and relations in a local cohomology model give the categorical homology on that open. Both objects are cokernels of the same map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Actual
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}
open Stein.Open Locality
variable {C : ShortComplex (SheafOfModules.{0} R)} (H : Model C.f C.g M U)


def takeClass (V : Opens Y) (i : V ≤ U) (x : Sec C.cycles V) : Sec M V :=
  H.cl i (action C.iCycles V x) (action_null C.iCycles_g x)

theorem take_sum (i : V ≤ U) [Fintype I] (x : I → Sec C.cycles V) (a : Row R I V) :
    takeClass (C := C) H V i (∑ l, a l • x l) =
      ∑ l, a l • takeClass (C := C) H V i (x l) := by
  have h : action C.g V (lin (fun l => action C.iCycles V (x l)) le_rfl a) = 0 := by
    rw [← lin_act]
    exact action_null C.iCycles_g _
  have e := H.sum i _ (fun l => action_null C.iCycles_g (x l)) le_rfl a h
  simpa only [takeClass,lin,rst_id,map_sum,map_smul] using e

def project : restrict U C.cycles ⟶ restrict U M where
  val := {
    app := fun V => ModuleCat.ofHom
      (X := Sec (restrict U C.cycles) V.unop) (Y := Sec (restrict U M) V.unop)
      { toFun := takeClass (C := C) H _ (up_le U)
        map_add' := by
          intro x y
          simpa only [Fintype.sum_bool,Bool.cond_true,Bool.cond_false,one_smul] using
            take_sum (C := C) H (up_le U (Y := V.unop)) (fun b => cond b x y) (fun _ => 1)
        map_smul' := by
          intro a x
          simpa only [Fintype.sum_unique] using!
            take_sum (C := C) H (up_le U (Y := V.unop)) (fun _ : Unit => x) (fun _ => a) }
    naturality := by
      intro V W i
      ext x
      let k := up_mono U i.unop.le
      change takeClass (C := C) H _ _ (rst C.cycles k x) =
        rst M k (takeClass (C := C) H _ _ x)
      unfold takeClass
      have he := H.res (up_le U) k _ (action_null C.iCycles_g x)
        (by rw [action_res,action_null C.iCycles_g,rst_zero])
      exact Eq.trans (by congr 1; exact action_res _ _ _) he }

theorem epi : Epi (project (C := C) H) := by
  apply epi_of_lifts
  intro V s p hp
  obtain ⟨W,i,hw,x,hx,he⟩ := H.onto (up_le U) s p ((up_mem U p).mpr hp)
  let j := lift U i
  obtain ⟨z,hz⟩ := Homology.inc_lift C x hx
  refine ⟨down U W,j,hw,rst C.cycles (Stein.Open.cut U W) z,?_⟩
  change takeClass (C := C) H _ _ (rst C.cycles _ z) = rst M (up_mono _ j) s
  have eq : takeClass (C := C) H W (i.trans (up_le U)) z = rst M i s := by
    unfold takeClass
    refine Eq.trans ?_ he
    congr 1
  unfold takeClass
  have h := H.res (i.trans (up_le U)) (Stein.Open.cut U W) _ (action_null C.iCycles_g z)
    (by rw [action_res,action_null C.iCycles_g,rst_zero])
  rw [show H.cl _ _ _ = _ from eq,rst_rst] at h
  exact Eq.trans (by congr 1; exact action_res _ _ _) h

theorem zero : (resF U R).map C.toCycles ≫ project (C := C) H = 0 := by
  ext V s
  change takeClass (C := C) H _ _ (action C.toCycles _ s) = 0
  unfold takeClass
  rw [H.exact,Homology.bound]
  intro p hp
  exact ⟨_,le_rfl,hp,s,(rst_id _ _).symm⟩

theorem isExact : (ShortComplex.mk _ _ (zero (C := C) H)).Exact := by
  apply (Transfer.exact_iff _).mpr
  intro V s hs p hp
  obtain ⟨W,i,hw,x,hx⟩ := (H.exact (up_le U) _ (action_null C.iCycles_g s)).mp hs
    p ((up_mem U p).mpr hp)
  refine ⟨down U W,lift U i,hw,rst C.X₁ (Stein.Open.cut U W) x,?_⟩
  apply Homology.inc_inj C
  change action C.iCycles _ (action C.toCycles _ _) =
    action C.iCycles _ (rst C.cycles (up_mono U (lift U i)) s)
  rw [Homology.bound,action_res,hx,rst_rst,action_res]

def iso : restrict U C.homology ≅ restrict U M := by
  have e := Homology.model C U
  haveI := epi (C := C) H
  haveI := epi (C := C) e
  exact IsColimit.coconePointUniqueUpToIso
    (isExact (C := C) e).gIsCokernel (isExact (C := C) H).gIsCokernel

end Oka.Grauert.Actual
