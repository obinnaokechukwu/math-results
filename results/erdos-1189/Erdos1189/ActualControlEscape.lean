module
public import Erdos1189.SwitchPrimeAlphabet
public import Erdos1189.PatternPrimeRosters
public import Erdos1189.ControlExclusionMembership

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

section Escape
variable {I:Type*} [DecidableEq I] {Q:I → Type*} [∀ a,DecidableEq (Q a)]
variable {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
variable {w:ConstructionType large u x → ℕ} {root:ℕ}
variable {s:I → Fin h → ℕ} {t:Fin b → ℕ} {l:I → ℕ}
variable {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
local notation "Row" => ConstructionRow w root s t l D c W
local notation "Coord" => ConstructionCoordinate I Q h b
local notation "BlockRoot" => rootBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)
local notation "BlockCode" => codeUnaryBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)
local notation "BlockSwitch" => rootSwitchBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)
local notation "BlockPrime" => codePrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)
local notation "BlockSP" => switchPrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)

/-- Construct the complete actual digit word from chosen root,
surviving codewords, prime digits, and switch digits. -/
def arbitraryControlWord (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (z:Fin root) (code:∀ i,ActualBinCodeword p R a i)
    (prime:∀ i:I,∀ q:Q i,Fin (p i q)) (sw:∀ j:Fin b,Fin (t j)) :
    Word (constructionAlphabet root s t p)
  | .root=>z
  | .code i v=>(code i v).val
  | .prime i q=>prime i q
  | .switch j=>sw j

/-- Direct physical verification that a word assembled from actual
surviving alphabets and avoiding the actual remaining pattern rows
escapes every retained row, regardless of its reassigned digits.
Every one of the five control block kinds is read back explicitly. -/
theorem actual_control_escape (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (z:Fin root) (hz:z∈actualRootSurvivors p R a)
    (code:∀ i,ActualBinCodeword p R a i)
    (prime:∀ i:I,∀ q:Q i,Fin (p i q))
    (hprime:∀ i q,prime i q∈actualCodeSurvivors p R a i q (code i))
    (sw:∀ j:Fin b,Fin (t j))
    (hsw:∀ j,sw j∈actualSwitchSurvivors p R a j z)
    (hsp:∀ i (j:{j:Fin b // j≤i}) q r,r∈R∩BlockSP i j q →
      sw i≠a r (.switch i) ∨ prime (large j.val) q≠a r (.prime (large j.val) q))
    (hpattern:∀ r:ConstructionPattern Q w,.inl r∈R →
      ∃ q∈patternPrimeSet r,prime q.1 q.2≠a (.inl r) (.prime q.1 q.2)) :
    ¬RowCovers constructionRowSupport R a := by
  intro hcover
  let word:=arbitraryControlWord p R a z code prime sw
  obtain ⟨r,hr,hh⟩:=hcover word
  rcases r with r|r
  · obtain ⟨q,hq,hn⟩:=hpattern r hr
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hq
    subst q
    apply hn
    exact hh _ (Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩)
  · rcases r with k|r
    · let r:Row:=.inr (.inl k)
      have hb:r∈BlockRoot:= (constructionBlock_mem _ _).mpr ⟨k,rfl⟩
      have hp:z=a r .root:=hh (.root:Coord) (by change (.root:Coord)∈({.root}:Finset Coord);simp)
      apply (Finset.mem_sdiff.mp hz).2
      exact Finset.mem_image.mpr ⟨r,Finset.mem_inter.mpr ⟨hr,hb⟩,hp.symm⟩
    · rcases r with r|r
      · obtain ⟨i,v,k⟩:=r
        let r:Row:=.inr (.inr (.inl ⟨i,v,k⟩))
        have hb:r∈BlockCode i v:=(constructionBlock_mem _ _).mpr ⟨k,rfl⟩
        have hp:(code i v).val=a r (.code i v):=hh (.code i v:Coord) (by change (.code i v:Coord)∈({.code i v}:Finset Coord);simp)
        apply (Finset.mem_sdiff.mp (code i v).property).2
        exact Finset.mem_image.mpr ⟨r,Finset.mem_inter.mpr ⟨hr,hb⟩,hp.symm⟩
      · rcases r with r|r
        · obtain ⟨i,k⟩:=r
          let r:Row:=.inr (.inr (.inr (.inl ⟨i,k⟩)))
          have hb:r∈BlockSwitch i:=(constructionBlock_mem _ _).mpr ⟨k,rfl⟩
          have hroot:z=a r .root:=hh (.root:Coord) (by change (.root:Coord)∈({.root,.switch i}:Finset Coord);simp)
          have hswitch:sw i=a r (.switch i):=hh (.switch i:Coord) (by change (.switch i:Coord)∈({.root,.switch i}:Finset Coord);simp)
          have hmem:=hsw i
          unfold actualSwitchSurvivors switchSurvivors at hmem
          apply (Finset.mem_sdiff.mp hmem).2
          exact switchExcluded_mem_of_matches R (BlockSwitch i) (fun r=>a r .root)
            (fun r=>a r (.switch i)) z (sw i) r (Finset.mem_inter.mpr ⟨hr,hb⟩) hroot.symm hswitch.symm
        · rcases r with r|r
          · obtain ⟨i,q,v,k⟩:=r
            let r:Row:=.inr (.inr (.inr (.inr (.inl ⟨i,q,v,k⟩))))
            have hb:r∈BlockPrime i q v:=(constructionBlock_mem _ _).mpr ⟨k,rfl⟩
            have hcode:(code i v).val=a r (.code i v):=hh (.code i v:Coord)
              (by change (.code i v:Coord)∈({.code i v,.prime i q}:Finset Coord);simp)
            have hp:prime i q=a r (.prime i q):=hh (.prime i q:Coord)
              (by change (.prime i q:Coord)∈({.code i v,.prime i q}:Finset Coord);simp)
            have hmem:=hprime i q
            unfold actualCodeSurvivors codeSurvivors at hmem
            apply (Finset.mem_sdiff.mp hmem).2
            exact codeExcluded_mem_of_matches R (BlockPrime i q) (fun r v=>a r (.code i v))
              (fun r=>a r (.prime i q)) (fun v=>(code i v).val) v (prime i q) r
              (Finset.mem_inter.mpr ⟨hr,hb⟩) hcode.symm hp.symm
          · obtain ⟨i,j,q,k⟩:=r
            let r:Row:=.inr (.inr (.inr (.inr (.inr ⟨i,j,q,k⟩))))
            have hb:r∈BlockSP i j q:=(constructionBlock_mem _ _).mpr ⟨k,rfl⟩
            have hswi:sw i=a r (.switch i):=hh (.switch i:Coord)
              (by change (.switch i:Coord)∈({.switch i,.prime (large j.val) q}:Finset Coord);simp)
            have hp:prime (large j.val) q=a r (.prime (large j.val) q):=hh (.prime (large j.val) q:Coord)
              (by change (.prime (large j.val) q:Coord)∈({.switch i,.prime (large j.val) q}:Finset Coord);simp)
            exact (hsp i j q r (Finset.mem_inter.mpr ⟨hr,hb⟩)).elim (fun h=>h hswi) (fun h=>h hp)

end Escape
end Erdos1189
