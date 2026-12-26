module
public import WindowTexActualR6FirstOrderPrefixMaterial
public import WindowTexActualR6AllLanePhysicalRestMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The comparator proper-prefix overlay is redundant when the exact
actual complete fallback bank already has those ordinary comparator
rows. Its three real terminals and every other control delegate; the
first ordinary producing states stay inside the first thirteen local
indices, not the final moving-ready retag. This is a static row
equivalence, not an equivalence between unrelated old programs. -/
theorem texActualR6FirstOrderOverlayFallbackEqualityMaterial {q n a b : Nat}
    (W : TexActualR6CoreWidthsMaterial) (np : 0<n) (room : n≤W.epochAllLaneModes)
    (width : 13≤W.epochAllLaneModes) (nRoom : 14≤n)
    (order : Table 13 a b) (bank : Table n a b)
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (ordinary : ∀ (i : Fin 13),i≠8→i≠10→i≠12→∀ x y,
      let embed:=fun j : Fin 13=> (⟨j.val,by have h:=j.isLt; omega⟩ : Fin n)
      let row:=order i x y
      bank (embed i) x y=⟨embed row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) :
    let fallback:=texActualR6AllLanePhysicalRestMaterial W np room bank rest
    texActualR6FirstOrderPrefixSuffixMaterial W width order fallback=fallback :=by
  intro fallback
  funext z x y
  let off:=texActualR6CoreOffsetMaterial W 8
  by_cases inside : off≤z.val ∧ z.val<off+13
  · let i : Fin 13:=⟨z.val-off,by omega⟩
    have atI : z.val=off+i.val:=by dsimp [i]; omega
    by_cases terminal : i=8∨i=10∨i=12
    · unfold texActualR6FirstOrderPrefixSuffixMaterial
      rw [dite_eq_left inside]
      have idx : (⟨z.val-texActualR6CoreOffsetMaterial W 8,by omega⟩ : Fin 13)=i:=Fin.ext rfl
      simp only
      rw [idx,ite_eq_left terminal]
    · have off8 : i≠8:=fun h=>terminal (Or.inl h)
      have off10 : i≠10:=fun h=>terminal (Or.inr (Or.inl h))
      have off12 : i≠12:=fun h=>terminal (Or.inr (Or.inr h))
      let embed (j : Fin 13) : Fin n:=⟨j.val,by have h:=j.isLt; omega⟩
      let rRoom : 0+n≤texActualR6CoreRangeWidthMaterial W 8:=by
        change 0+n≤W.epochAllLaneModes
        simpa only [Nat.zero_add] using room
      let zr:=texActualR6RangeExtraIndexMaterial W (8:Fin 23) (texActualR6MovingRangeSubLocalMaterial W 8 0 rRoom (embed i))
      have sameZ : z=zr:=by
        apply Fin.ext
        change z.val=off+(0+i.val)
        rw [atI,Nat.zero_add]
      have native:=texActualR6AllLanePhysicalRestRowMaterial W np room bank rest (embed i) x y
      let row:=order i x y
      have rawRow : bank (embed i) x y=⟨embed row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩:=ordinary i off8 off10 off12 x y
      change fallback zr x y=⟨texActualR6MovingRangeSubRetagMaterial q W 8 0 rRoom
        (fun l=>if l=⟨n-1,by omega⟩ then some (texActualR6MovingFirstReadyModeMaterial q W) else none) (bank (embed i) x y).state,
          (bank (embed i) x y).writeA,(bank (embed i) x y).writeB,(bank (embed i) x y).moveA,(bank (embed i) x y).moveB⟩ at native
      rw [rawRow] at native
      have notStop : embed row.state ≠ (⟨n-1,by omega⟩ : Fin n) :=by
        intro eq
        have eqv:=congrArg Fin.val eq
        change row.state.val=n-1 at eqv
        have cap:=row.state.isLt
        omega
      have retag : texActualR6MovingRangeSubRetagMaterial q W 8 0 rRoom
          (fun l=>if l=⟨n-1,by omega⟩ then some (texActualR6MovingFirstReadyModeMaterial q W) else none) (embed row.state)=
          texActualR6FirstOrderModeMaterial q W width row.state :=by
        unfold texActualR6MovingRangeSubRetagMaterial
        simp only [ite_eq_right notStop]
        apply congrArg (texActualR6CoreModeMaterial q W 8)
        apply Fin.ext
        change 0+row.state.val=row.state.val
        exact Nat.zero_add _
      have sameFallback : fallback z x y=⟨texActualR6FirstOrderModeMaterial q W width row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ :=by
        rw [sameZ]
        exact native.trans (congrArg (fun state=> (⟨state,row.writeA,row.writeB,row.moveA,row.moveB⟩ : Instruction (q+texActualR6CoreExtraMaterial W) a b)) retag)
      have overlay:=texActualR6FirstOrderPrefixSuffixExactRowMaterial W width order fallback i off8 off10 off12 x y
      have zz : (⟨off+i.val,by
        have cap:=i.isLt
        have total:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 8 23 (by decide)
        change off+W.epochAllLaneModes≤texActualR6CoreExtraMaterial W at total
        omega⟩ : Fin (texActualR6CoreExtraMaterial W))=z :=Fin.ext atI.symm
      rw [zz] at overlay
      exact overlay.trans sameFallback.symm
  · unfold texActualR6FirstOrderPrefixSuffixMaterial
    exact dite_eq_right inside

end TwoTapes.Physical.Preparation
