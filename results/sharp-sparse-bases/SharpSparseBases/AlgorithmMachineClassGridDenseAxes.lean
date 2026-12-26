module
public import SharpSparseBases.AlgorithmMachineClassDenseReverseJoin
public import SharpSparseBases.AlgorithmMachineLocalGridLookup
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ClassGridDenseAxes
open LocalGridMembership LocalOdometer LocalDense
variable {d R N C:ℕ} {Z:Fin d→Type} {b:Fin d→ℕ}
inductive Axis (d:ℕ) | row | mid (i:Fin d) | last deriving DecidableEq,Fintype,Repr

def axisOrder (d:ℕ):Fin (d+2)→Axis d:=Fin.cases .row (Fin.lastCases .last Axis.mid)
@[simp] theorem order_row (d:ℕ):axisOrder d 0=.row:=rfl
@[simp] theorem order_mid (i:Fin d):axisOrder d i.castSucc.succ=.mid i:=by simp [axisOrder]
@[simp] theorem order_last (d:ℕ):axisOrder d (Fin.last d).succ=.last:=by simp only [axisOrder,Fin.cases_succ,Fin.lastCases_last]

@[simp] theorem order_last_direct (d:ℕ):axisOrder d (Fin.last (d+1))=.last:=by
  exact order_last d

def axisSize (R N:ℕ) (b:Fin d→ℕ):Axis d→ℕ
  | .row=>R | .mid i=>b i | .last=>N
def label (rz:∀i,Z i≃Fin (b i)):(t:Axis d)→Fin (axisSize R N b t)→Recount.Label R N Z
  | .row,x=>.inl x
  | .mid i,z=>.inr (.inl ⟨i,(rz i).symm z⟩)
  | .last,y=>.inr (.inr y)
def digit (rz:∀i,Z i≃Fin (b i)) (p:GridCell (Fin R) (Fin N) Z):(t:Axis d)→Fin (axisSize R N b t)
  | .row=>p.1
  | .mid i=>rz i (p.2.1 i)
  | .last=>p.2.2
def rad (R N:ℕ) (b:Fin d→ℕ) (j:Fin (d+2)):ℕ:=axisSize R N b (axisOrder d j.rev)
def labels (rz:∀i,Z i≃Fin (b i)) (j:Fin (d+2)):Fin (rad R N b j)→Recount.Label R N Z:=label rz (axisOrder d j.rev)
def digits (rz:∀i,Z i≃Fin (b i)) (p:GridCell (Fin R) (Fin N) Z) (j:Fin (d+2)):Fin (rad R N b j):=
  digit rz p (axisOrder d j.rev)

theorem ofFn_rev {K:ℕ} {A:Type} (f:Fin K→A):
    List.ofFn (fun j=>f j.rev)=(List.ofFn f).reverse:=by
  apply List.ext_getElem
  · simp
  · intro i h h'
    rw [List.getElem_ofFn,List.getElem_reverse,List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp
    omega

theorem rad_list (R N:ℕ) (b:Fin d→ℕ): (List.ofFn (rad R N b)).reverse=dims d R N b:=by
  unfold rad
  rw [ofFn_rev (fun j=>axisSize R N b (axisOrder d j)),List.reverse_reverse,List.ofFn_succ,List.ofFn_succ_last]
  simp [axisSize,dims]

theorem digits_list (rz:∀i,Z i≃Fin (b i)) (p:GridCell (Fin R) (Fin N) Z):
    (List.ofFn (fun j=>(digits rz p j).val)).reverse=key (Equiv.refl _) rz (Equiv.refl _) p:=by
  unfold digits
  rw [ofFn_rev (fun j=>(digit rz p (axisOrder d j)).val),List.reverse_reverse,List.ofFn_succ,List.ofFn_succ_last]
  have hm (i:Fin d):(digit rz p (axisOrder d i.castSucc.succ)).val=(rz i (p.2.1 i)).val:=by rw [order_mid];rfl
  have hl:(digit rz p (axisOrder d (Fin.last (d+1)))).val=p.2.2.val:=by rw [order_last_direct];rfl
  simp [key,hm,hl]
  rfl

theorem label_hit [∀i,DecidableEq (Z i)] (rz:∀i,Z i≃Fin (b i)) (p:GridCell (Fin R) (Fin N) Z)
    (t:Axis d) (z:Fin (axisSize R N b t)):
    Recount.labelHit (singleBox p) (label rz t z)=decide (z=digit rz p t):=by
  cases t with
  | row=>
    let zR:Fin R:=z
    change decide (zR∈({p.1}:Finset (Fin R)))=decide (zR=p.1)
    apply Bool.eq_iff_iff.mpr;exact (by simp only [decide_eq_true_eq,Finset.mem_singleton])
  | last=>
    let zN:Fin N:=z
    change decide (zN∈({p.2.2}:Finset (Fin N)))=decide (zN=p.2.2)
    apply Bool.eq_iff_iff.mpr;exact (by simp only [decide_eq_true_eq,Finset.mem_singleton])
  | mid i=>
    let zM:Fin (b i):=z
    change decide ((rz i).symm zM∈({p.2.1 i}:Finset (Z i)))=decide (zM=rz i (p.2.1 i))
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Finset.mem_singleton]
    constructor
    · intro h
      simpa only [Equiv.apply_symm_apply] using congrArg (rz i) h
    · intro h
      simpa only [Equiv.symm_apply_apply] using congrArg (rz i).symm h

theorem labels_complete (rz:∀i,Z i≃Fin (b i)) (q:Recount.Label R N Z):
    q∈ClassDense.blockOrder (rad R N b) (labels rz) := by
  have hs (j:Fin (d+2)) (z:Fin (rad R N b j)):labels rz j z∈ClassDense.blockOrder (rad R N b) (labels rz):=by
    unfold ClassDense.blockOrder
    apply List.mem_flatten.mpr
    refine ⟨List.ofFn (labels rz j),?_,List.mem_ofFn.mpr ⟨z,rfl⟩⟩
    exact List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩)
  have ht {t u:Axis d} (he:t=u) (z:Fin (axisSize R N b t)):
      label rz u (Fin.cast (congrArg (axisSize R N b) he) z)=label rz t z:=by
    subst u;rfl
  have hm (j:Fin (d+2)) (z:Fin (axisSize R N b (axisOrder d j))):
      label rz (axisOrder d j) z∈ClassDense.blockOrder (rad R N b) (labels rz):=by
    have he:axisOrder d j=axisOrder d j.rev.rev:=congrArg (axisOrder d) (Fin.rev_rev j).symm
    let z':Fin (rad R N b j.rev):=Fin.cast (congrArg (axisSize R N b) he) z
    have H:=hs j.rev z'
    have E:labels rz j.rev z'=label rz (axisOrder d j) z:=ht he z
    rw [E] at H
    exact H
  have hsurr:Function.Surjective (axisOrder d):=by
    intro t
    cases t with
    | row=>exact ⟨0,order_row d⟩
    | mid i=>exact ⟨i.castSucc.succ,order_mid i⟩
    | last=>exact ⟨(Fin.last d).succ,order_last d⟩
  have hall (t:Axis d) (z:Fin (axisSize R N b t)):
      label rz t z∈ClassDense.blockOrder (rad R N b) (labels rz):=by
    obtain ⟨j,hj⟩:=hsurr t
    let z':Fin (axisSize R N b (axisOrder d j)):=Fin.cast (congrArg (axisSize R N b) hj.symm) z
    have H:=hm j z'
    have E:label rz (axisOrder d j) z'=label rz t z:=ht hj.symm z
    rw [E] at H
    exact H
  cases q with
  | inl x=>exact hall .row x
  | inr q=>
    cases q with
    | inl z=>simpa [label] using hall (.mid z.1) (rz z.1 z.2)
    | inr y=>exact hall .last y

theorem class_at_address [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
    (rz:∀i,Z i≃Fin (b i)) (hr:∀i,0<rad R N b i)
    (p:GridCell (Fin R) (Fin N) Z) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hinc:∀c a,a∈incidence c↔a∈E c)
    (remaining:Finset (Fin C)) (target:ℕ):
    (ClassDense.denseTable (rad R N b) (Bitmap.mask remaining)
      (Recount.sourceRequests (ClassDense.blockOrder (rad R N b) (labels rz)) incidence) target)[address
      (dims d R N b) (key (Equiv.refl _) rz (Equiv.refl _) p)]?=
      some (decide (p∈dyadicClass (restrictRemaining E remaining) target)):=by
  rw [←rad_list R N b,←digits_list rz p]
  exact ClassDense.source_dense_at_address_reverse (rad R N b) hr (digits rz p) (labels rz) (labels_complete rz) p
    (fun i z=>label_hit rz p (axisOrder d i.rev) z) E incidence hinc remaining target

def cellAddress (rz:∀i,Z i≃Fin (b i)) (p:GridCell (Fin R) (Fin N) Z):Fin (dims d R N b).prod:=
  ⟨address (dims d R N b) (key (Equiv.refl _) rz (Equiv.refl _) p),
    address_lt _ _ (key_valid (Equiv.refl _) rz (Equiv.refl _) p)⟩

theorem cellAddress_injective (rz:∀i,Z i≃Fin (b i)):
    Function.Injective (cellAddress (R:=R) (N:=N) rz):=by
  intro c c' h
  have ha:=congrArg Fin.val h
  have hp:=keys_at _ _ (key_valid (Equiv.refl _) rz (Equiv.refl _) c)
  have hq:=keys_at _ _ (key_valid (Equiv.refl _) rz (Equiv.refl _) c')
  change address (dims d R N b) (key (Equiv.refl _) rz (Equiv.refl _) c)=
    address (dims d R N b) (key (Equiv.refl _) rz (Equiv.refl _) c') at ha
  rw [ha,hq] at hp
  exact key_injective (Equiv.refl _) rz (Equiv.refl _) (Option.some.inj hp).symm

theorem cellAddress_surj [∀i,Fintype (Z i)] (rz:∀i,Z i≃Fin (b i)):
    Function.Surjective (cellAddress (R:=R) (N:=N) rz):=by
  have hcard:Fintype.card (GridCell (Fin R) (Fin N) Z)=Fintype.card (Fin (dims d R N b).prod):=by
    have hZ (i:Fin d):Fintype.card (Z i)=b i:=by simpa using Fintype.card_congr (rz i)
    simp [GridCell,GridTuple,Fintype.card_prod,Fintype.card_pi,dims,List.prod_append,List.prod_ofFn,hZ]
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨cellAddress_injective rz,hcard⟩).2

theorem dense_table_exact [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
    (rz:∀i,Z i≃Fin (b i)) (hr:∀i,0<rad R N b i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hinc:∀c a,a∈incidence c↔a∈E c)
    (remaining:Finset (Fin C)) (target:ℕ):
    ClassDense.denseTable (rad R N b) (Bitmap.mask remaining)
      (Recount.sourceRequests (ClassDense.blockOrder (rad R N b) (labels rz)) incidence) target=
    LocalDense.table (predicate (Equiv.refl _) rz (Equiv.refl _) (dyadicClass (restrictRemaining E remaining) target)) (dims d R N b) :=by
  let A:=ClassDense.denseTable (rad R N b) (Bitmap.mask remaining)
      (Recount.sourceRequests (ClassDense.blockOrder (rad R N b) (labels rz)) incidence) target
  let F:=dyadicClass (restrictRemaining E remaining) target
  let B:=LocalDense.table (predicate (Equiv.refl _) rz (Equiv.refl _) F) (dims d R N b)
  have hA:A.length=(dims d R N b).prod:=by
    unfold A ClassDense.denseTable SingleMaskEnum.allMasks
    simp only [List.length_map,List.length_range]
    rw [initial_capacity _ hr,←rad_list R N b,List.prod_reverse]
  have hB:B.length=(dims d R N b).prod:=by simp [B,LocalDense.table,keys_length]
  apply List.ext_getElem
  · exact hA.trans hB.symm
  · intro i ha hb
    have hi:i<(dims d R N b).prod:=hA ▸ ha
    obtain ⟨p,hp⟩:=cellAddress_surj (R:=R) (N:=N) rz ⟨i,hi⟩
    have he:address (dims d R N b) (key (Equiv.refl _) rz (Equiv.refl _) p)=i:=congrArg Fin.val hp
    have h₁:=class_at_address rz hr p E incidence hinc remaining target
    have h₂:=LocalDense.table_at (predicate (Equiv.refl _) rz (Equiv.refl _) F) _ _
      (key_valid (Equiv.refl _) rz (Equiv.refl _) p)
    rw [predicate_exact] at h₂
    rw [he] at h₁ h₂
    change A[i]?=some (decide (p∈F)) at h₁
    change B[i]?=some (decide (p∈F)) at h₂
    rw [List.getElem?_eq_getElem ha] at h₁
    rw [List.getElem?_eq_getElem hb] at h₂
    exact Option.some.inj (h₁.trans h₂.symm)

end SharpSparseBases.Algorithm.Binary.ClassGridDenseAxes
