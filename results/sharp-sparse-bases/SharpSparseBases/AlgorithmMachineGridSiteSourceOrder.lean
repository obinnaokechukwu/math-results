module
public import SharpSparseBases.AlgorithmMachineGridSiteOrder
public import SharpSparseBases.AlgorithmMachineGridChosenLabels

/-! Source Cartesian enumeration has exactly the physical odometer
order: row outermost, natural intermediate axes in their given order,
last column innermost. No permutation of raw marks or class bits. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridChosenSource
open Turing ConditionalTM2 SharpSparseBases.Algorithm LocalDense LocalOdometer

theorem range_projection (n:ℕ):List.ofFn (fun i:Fin n=>i.val)=List.range n:=by
  apply List.ext_getElem (by simp)
  intro i hi hi';simp

theorem flatMap_congr {A B:Type} {xs:List A} {f g:A→List B} (h:∀ x∈xs,f x=g x):xs.flatMap f=xs.flatMap g:=by
  rw [List.flatMap_def,List.flatMap_def,List.map_congr_left h]

theorem keys_append (a b:List ℕ):keys (a++b)=(keys a).flatMap fun x=>(keys b).map (x++·):=by
  induction a with
  | nil=>simp [keys]
  | cons n ns ih=>
    simp only [List.cons_append,keys,ih,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,List.cons_append]

theorem keys_enum {d:ℕ} (b:Fin d→ℕ):
    (enumIndex b).map (fun p=>List.ofFn (fun i=>(p i).val))=keys (List.ofFn b) := by
  induction d with
  | zero=>simp [enumIndex,enumeratePi,keys]
  | succ d ih=>
    rw [List.ofFn_succ,keys]
    simp only [enumIndex,enumeratePi,List.map_flatMap,List.map_map,Function.comp_def]
    have h:(List.ofFn (id:Fin (b 0)→Fin (b 0))).map Fin.val=List.range (b 0):=by rw [List.map_ofFn];exact range_projection _
    rw [←h,List.flatMap_map]
    apply flatMap_congr
    intro i hi
    have h' := ih (fun j=>b j.succ)
    unfold enumIndex at h'
    rw [←h']
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro p hp
    rw [List.ofFn_succ]
    rfl

variable {d R N C : ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ}
def sourceSites (R N:ℕ) (b:Fin d→ℕ):List (Fin R×GridIndex b×Fin N):=
  (List.ofFn (fun x:Fin R=>x)).flatMap fun x=>(siteOrder b N).map fun p=>(x,p.1,p.2)

theorem sourceKeys (rz:∀ i,Z i≃Fin (z i)) (g:GridDraw Z b):
    (sourceSites R N b).map (fun p=>List.ofFn (coords p.1 p.2.1 p.2.2))=keys (List.ofFn (fun i=>(chosen rz g (R:=R) (N:=N) i).length)) := by
  rw [chosen_length rz g,LocalGridLookup.rad_list]
  unfold LocalGridMembership.dims
  rw [keys,keys_append,←keys_enum b]
  have hR:(List.ofFn (id:Fin R→Fin R)).map Fin.val=List.range R:=by rw [List.map_ofFn];exact range_projection _
  rw [←hR,List.flatMap_map]
  simp only [sourceSites,List.map_flatMap,List.map_map,Function.comp_def]
  apply flatMap_congr
  intro x hx
  simp only [siteOrder,List.map_flatMap,List.map_map,List.flatMap_map,Function.comp_def,keys]
  apply flatMap_congr
  intro p hp
  have hN:(List.ofFn (id:Fin N→Fin N)).map Fin.val=List.range N:=by rw [List.map_ofFn];exact range_projection _
  rw [←hN,List.flatMap_map]
  have hm (l:List (Fin N)) : l.flatMap (fun y=>[x.val::(List.ofFn (fun i=>(p i).val)++[y.val])])=l.map (fun y=>x.val::(List.ofFn (fun i=>(p i).val)++[y.val])):=by
    induction l with
    | nil=>rfl
    | cons y ys ih=>simp [ih]
  simp only [List.map_cons,List.map_nil]
  rw [hm,List.map_ofFn,List.map_ofFn]
  apply congrArg List.ofFn
  funext y
  change List.ofFn (coords x p y)=_
  rw [coords,List.ofFn_cons,ofFn_snoc]
  rfl

theorem sourceCap (rz:∀ i,Z i≃Fin (z i)) (g:GridDraw Z b) (ha:∀i,0<(chosen rz g (R:=R) (N:=N) i).length):
    capacity (initialState (GridSiteLoop.radices (chosen rz g (R:=R) (N:=N))))=(sourceSites R N b).length := by
  have h:=congrArg List.length (sourceKeys (R:=R) (N:=N) rz g)
  simp only [List.length_map,keys_length] at h
  rw [initial_capacity (GridSiteLoop.radices (chosen rz g (R:=R) (N:=N))) (fun i=>ha i.rev),h]
  change (List.ofFn (fun i=>(chosen rz g (R:=R) (N:=N) i.rev).length)).prod=_
  rw [←GridSiteLoop.ofFn_reverse (fun i:Fin (d+2)=>(chosen rz g (R:=R) (N:=N) i).length),List.prod_reverse]

theorem sourceIndex (rz:∀ i,Z i≃Fin (z i)) (g:GridDraw Z b) (ha:∀i,0<(chosen rz g (R:=R) (N:=N) i).length)
    (n:ℕ) (hn:n<(sourceSites R N b).length):
    let p:=(sourceSites R N b)[n]
    GridSiteLoop.index (iterate (initialState (GridSiteLoop.radices (chosen rz g (R:=R) (N:=N)))) n)=coords p.1 p.2.1 p.2.2 := by
  intro p
  let axes:=chosen rz g (R:=R) (N:=N)
  have he:=GridSiteLoop.actual_key axes ha n (by rwa [sourceCap rz g ha])
  rw [←sourceKeys rz g] at he
  simp only [List.getElem?_map,List.getElem?_eq_getElem hn,Option.map_some,Option.some.injEq] at he
  exact List.ofFn_injective he.symm
end SharpSparseBases.Algorithm.Binary.GridChosenSource
