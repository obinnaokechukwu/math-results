module
public import SharpSparseBases.AlgorithmMachineSingletonPositive
public import SharpSparseBases.AlgorithmMachineGridSiteSourceOrder
public import SharpSparseBases.AlgorithmMachineGridClassAlias
public import SharpSparseBases.AlgorithmMachineTrialListSource
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SingletonSourceOrder
open SharpSparseBases.Algorithm WeightedGreedy LocalDense LocalOdometer
open ClassGridDenseAxes GridChosenSource
variable {d R N C:ℕ} {Z:Fin d→Type} {b:Fin d→ℕ}

def sites (R N:ℕ) (rz:∀i,Z i≃Fin (b i)):List (GridCell (Fin R) (Fin N) Z):=
  (sourceSites R N b).map fun p=>(p.1,fun i=>(rz i).symm (p.2.1 i),p.2.2)

theorem enum_equiv {d:ℕ} {Z:Fin d→Type} {b:Fin d→ℕ} (rz:∀i,Z i≃Fin (b i)):
    enumeratePi d Z (fun i=>List.ofFn (rz i).symm)=
      (enumIndex b).map (fun p i=>(rz i).symm (p i)):=by
  induction d with
  | zero=>
    simp [enumeratePi,enumIndex]
    funext i;exact Fin.elim0 i
  | succ d ih=>
    rw [enumeratePi]
    unfold enumIndex
    rw [enumeratePi]
    simp only [List.map_flatMap,List.map_map,Function.comp_def]
    have he:(List.ofFn (id : Fin (b 0)→Fin (b 0))).map (rz 0).symm=List.ofFn (rz 0).symm:=by
      simp [List.map_ofFn]
    rw [←he,List.flatMap_map]
    apply flatMap_congr
    intro a ha
    rw [ih (fun i=>rz i.succ)]
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro f hf
    funext j
    refine Fin.cases ?_ (fun i=>?_) j <;> rfl

theorem sites_exact (rz:∀i,Z i≃Fin (b i)):
    sites R N rz=(List.ofFn fun x:Fin R=>x).flatMap fun x=>
      (enumeratePi d Z (fun i=>List.ofFn (rz i).symm)).flatMap fun z=>
      (List.ofFn fun y:Fin N=>(x,z,y)):=by
  unfold sites sourceSites
  simp only [siteOrder,List.map_flatMap,List.map_ofFn,Function.comp_def]
  apply flatMap_congr
  intro x hx
  rw [enum_equiv rz,List.flatMap_map]

theorem site_keys (rz:∀i,Z i≃Fin (b i)):
    (sites R N rz).map (LocalGridMembership.key (Equiv.refl _) rz (Equiv.refl _))=
      keys (LocalGridMembership.dims d R N b):=by
  rw [sites_exact]
  simp only [List.map_flatMap,List.map_ofFn]
  unfold LocalGridMembership.dims
  rw [keys,keys_append,←keys_enum b]
  have hR:(List.ofFn (id:Fin R→Fin R)).map Fin.val=List.range R:=by rw [List.map_ofFn];exact range_projection _
  rw [←hR,List.flatMap_map]
  apply flatMap_congr
  intro x hx
  rw [enum_equiv rz,List.flatMap_map]
  simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  apply flatMap_congr
  intro p hp
  have hN:(List.ofFn (id:Fin N→Fin N)).map Fin.val=List.range N:=by rw [List.map_ofFn];exact range_projection _
  simp only [keys,List.map_cons,List.map_nil]
  rw [←hN,List.flatMap_map,List.map_flatMap]
  have hm (l:List (Fin N)) : l.flatMap (fun y=>[x.val::(List.ofFn (fun i=>(p i).val)++[y.val])])=l.map (fun y=>x.val::(List.ofFn (fun i=>(p i).val)++[y.val])):=by
    induction l with
    | nil=>rfl
    | cons y ys ih=>simp [ih]
  simp [LocalGridMembership.key]
  rw [hm,List.map_ofFn]; rfl


theorem site_length (rz:∀i,Z i≃Fin (b i)) (hr:∀i,0<rad R N b i):
    (sites R N rz).length=capacity (initialState (rad R N b)):=by
  have h:=congrArg List.length (site_keys (R:=R) (N:=N) rz)
  simp only [List.length_map,keys_length] at h
  rw [initial_capacity _ hr,←List.prod_reverse (List.ofFn (rad R N b)),rad_list]
  exact h

variable [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
omit [∀i,Fintype (Z i)] in
theorem allMasks_source (rz:∀i,Z i≃Fin (b i)) (hr:∀i,0<rad R N b i):
    SingleMaskEnum.allMasks (rad R N b)=
      (sites R N rz).map (fun p=>Recount.sourceRow (ClassDense.blockOrder (rad R N b) (labels rz)) (singleBox p)):=by
  let r:=rad R N b
  have hlen:=site_length (R:=R) (N:=N) rz hr
  apply List.ext_getElem
  · simp [SingleMaskEnum.allMasks,hlen]
  intro n ha hb
  have hn:n<capacity (initialState r):=by simpa [SingleMaskEnum.allMasks,r] using ha
  have hs:n<(sites R N rz).length:=by rwa [hlen]
  let p:=(sites R N rz)[n]'hs
  let axes:Fin (d+2)→List ℕ:=fun i=>List.range (r i.rev)
  have hrad:GridSiteLoop.radices axes=r:=by
    funext i
    simp [GridSiteLoop.radices,axes,Fin.rev_rev]
  have hpos:∀i,0<(axes i).length:=by intro i;simpa [axes] using hr i.rev
  have hdim:List.ofFn (fun i=>(axes i).length)=LocalGridMembership.dims d R N b:=by
    simp only [axes,List.length_range]
    rw [←GridSiteLoop.ofFn_reverse,rad_list]
  have hk:=GridSiteLoop.actual_key axes hpos n (by rwa [hrad])
  rw [hrad,hdim,←site_keys (R:=R) (N:=N) rz] at hk
  simp only [List.getElem?_map,List.getElem?_eq_getElem hs,Option.map_some,Option.some.injEq] at hk
  have he:(List.ofFn (fun j=>(digits rz p j).val)).reverse=
      List.ofFn (GridSiteLoop.index (iterate (initialState r) n)):=by
    rw [digits_list]
    exact hk
  rw [GridSiteLoop.ofFn_reverse] at he
  have hx:∀ j,((iterate (initialState r) n).1 j).length=(digits rz p j).val:=by
    intro j
    have h:=congrFun (List.ofFn_injective he) j.rev
    have heq: (fun k=>(digits rz p k).val) j.rev.rev=(fun k=>(digits rz p k).val) j:=congrArg (fun k=>(digits rz p k).val) (Fin.rev_rev j)
    exact (by simpa [GridSiteLoop.index,Fin.rev_rev] using h.symm.trans heq)
  have hm:=SingleMaskEnum.maskAt_digits r hr n (digits rz p) hx
  have hmask:=ClassDense.digitMask_blockOrder (rad R N b) (labels rz) (digits rz p)
    (Recount.labelHit (singleBox p)) (fun i z=>label_hit rz p (axisOrder d i.rev) z)
  simp only [SingleMaskEnum.allMasks,List.getElem_map,List.getElem_range]
  change SingleMaskEnum.maskAt r n=_
  exact hm.trans hmask


theorem positive_source (rz:∀i,Z i≃Fin (b i))
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c) (remaining:Finset (Fin C))
    (p:GridCell (Fin R) (Fin N) Z):
    let order:=ClassDense.blockOrder (rad R N b) (labels rz)
    SingletonPositive.positive (Recount.sourceRow order (singleBox p))
      (Bitmap.mask remaining) (Recount.sourceRequests order incidence)=
      decide (Marks (restrictRemaining E remaining) p).Nonempty:=by
  intro order
  unfold SingletonPositive.positive
  rw [ClassDense.residual_single_count order (labels_complete rz) E incidence hinc remaining p]
  simp [Finset.card_pos]

theorem filter_map_single (rz:∀i,Z i≃Fin (b i))
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c) (remaining:Finset (Fin C))
    (costMid:Fin d→ℚ) (costLast:ℚ) (hr:∀i,0<rad R N b i):
    let order:=ClassDense.blockOrder (rad R N b) (labels rz)
    ((SingleMaskEnum.allMasks (rad R N b)).filter
      (fun word=>SingletonPositive.positive word (Bitmap.mask remaining) (Recount.sourceRequests order incidence))).reverse=
      TrialList.sourceBoxes order (allSingleTrials (fun i=>List.ofFn (rz i).symm) E remaining costMid costLast):=by
  intro order
  rw [allMasks_source rz hr,List.filter_map]
  have hp:(fun p=>SingletonPositive.positive (Recount.sourceRow order (singleBox p))
      (Bitmap.mask remaining) (Recount.sourceRequests order incidence))=
      (fun p=>decide (Marks (restrictRemaining E remaining) p).Nonempty):=by
    funext p;exact positive_source rz E incidence hinc remaining p
  change ((sites R N rz).filter (fun p=>SingletonPositive.positive (Recount.sourceRow order (singleBox p)) (Bitmap.mask remaining) (Recount.sourceRequests order incidence)) |>.map (fun p=>Recount.sourceRow order (singleBox p))).reverse=_
  rw [hp]
  unfold TrialList.sourceBoxes
  rw [List.map_reverse]
  apply congrArg List.reverse
  rw [sites_exact]
  unfold allSingleTrials
  simp only [List.filter_flatMap,List.map_flatMap,List.map_filterMap]
  apply GridChosenSource.flatMap_congr
  intro x hx
  apply GridChosenSource.flatMap_congr
  intro z hz
  simp only [List.ofFn_eq_map]
  simp [List.filter_map,Function.comp_def]
  have H (l:List (Fin N)):
      ((l.filter (fun y=>decide (Marks (restrictRemaining E remaining) (x,z,y)).Nonempty)).map
        (fun y=>Recount.sourceRow order (singleBox (x,z,y))))=
      (l.filterMap (fun y=>if (Marks (restrictRemaining E remaining) (x,z,y)).Nonempty then
        some (Recount.sourceRow order (singleTrial (restrictRemaining E remaining) costMid costLast (x,z,y)).box) else none)):=by
    induction l with
    | nil=>rfl
    | cons y ys ih=>by_cases h:(Marks (restrictRemaining E remaining) (x,z,y)).Nonempty <;> simp [h,ih,singleTrial]
  exact H _
end SharpSparseBases.Algorithm.Binary.SingletonSourceOrder
