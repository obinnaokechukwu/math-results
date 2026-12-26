module
public import SharpSparseBases.AlgorithmMachineMultiplierTape

/-! Actual denominator-list selection from one stored canonical list.
A physical unary index identifies one omitted denominator. The source
is restored, every other literal encoded denominator is copied into
the output stream, with all moves and markers accounted. There is no
precomputed denominator product or supplied per-term suite of copies. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DenominatorSelect
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | source | index | saved | rev | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | head (passed : Bool) | choose | marker (keep passed : Bool) |
  bit (keep passed : Bool) | restore | emit | done | error
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def go (p : Phase) : Stmt := .goto fun _=>p
def retain (keep : Bool) (p : Stmt) : Stmt :=
  if keep then .push .rev (fun x=>x.getD false) p else p
def save (p : Stmt) : Stmt := .push .saved (fun x=>x.getD false) p
def pull (p : Stmt) : Stmt := .pop .source (fun _ x=>x) p
def machine : Phase→Stmt
  | .head false=>pull (.branch Option.isSome (save (.goto fun
      | some true=>.choose | _=>.error)) (go .error))
  | .head true=>pull (.branch Option.isSome (save (retain true (.goto fun
      | some true=>.marker true true | _=>.restore))) (go .error))
  | .choose=>.pop .index (fun _ x=>x) (.branch Option.isSome
      (.push .rev (fun _=>true) (go (.marker true false))) (go (.marker false true)))
  | .marker keep passed=>pull (.branch Option.isSome
      (save (retain keep (.goto fun | some true=>.bit keep passed | _=>.head passed))) (go .error))
  | .bit keep passed=>pull (.branch Option.isSome
      (save (retain keep (go (.marker keep passed)))) (go .error))
  | .restore=>.pop .saved (fun _ x=>x) (.branch Option.isSome
      (.push .source (fun x=>x.getD false) (go .restore)) (go .emit))
  | .emit=>.pop .rev (fun _ x=>x) (.branch Option.isSome
      (.push .out (fun x=>x.getD false) (go .emit)) (go .done))
  | .done | .error=>.halt
def owners (source index saved rev out : List Bool) : ∀ b,List (Alphabet b)
  | .source=>source | .index=>index | .saved=>saved | .rev=>rev | .out=>out
def cfg (p : Option Phase) (r : Register) (source index saved rev out : List Bool) : Cfg :=
  ⟨p,r,owners source index saved rev out⟩
def record (word : List Bool) : List Bool := true::CoeffLoad.bitField word
def records (ws : List (List Bool)) : List Bool := ws.flatMap record

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
private theorem begin_before (source ix saved rev : List Bool) (r : Register) :
    TM2.step machine (cfg (some (.head false)) r (true::source) ix saved rev [])=
      some (cfg (some .choose) (some true) source ix (true::saved) rev []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pull,save,go,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
private theorem begin_after (source saved rev : List Bool) (r : Register) :
    TM2.step machine (cfg (some (.head true)) r (true::source) [] saved rev [])=
      some (cfg (some (.marker true true)) (some true) source [] (true::saved) (true::rev) []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pull,save,retain,go,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
private theorem choose_keep (source ix saved rev : List Bool) :
    TM2.step machine (cfg (some .choose) (some true) source (false::ix) saved rev [])=
      some (cfg (some (.marker true false)) (some false) source ix saved (true::rev) []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
private theorem choose_skip (source saved rev : List Bool) :
    TM2.step machine (cfg (some .choose) (some true) source [] saved rev [])=
      some (cfg (some (.marker false true)) none source [] saved rev []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem marker_true (keep passed : Bool) (source ix saved rev : List Bool) (r : Register) :
    TM2.step machine (cfg (some (.marker keep passed)) r (true::source) ix saved rev [])=
      some (cfg (some (.bit keep passed)) (some true) source ix (true::saved)
        (if keep then true::rev else rev) []) := by
  cases keep <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,pull,save,retain,go,Function.update] <;>
    funext k <;> cases k <;> rfl
set_option linter.unusedSimpArgs false in
private theorem bit_step (keep passed a : Bool) (source ix saved rev : List Bool) :
    TM2.step machine (cfg (some (.bit keep passed)) (some true) (a::source) ix saved rev [])=
      some (cfg (some (.marker keep passed)) (some a) source ix (a::saved)
        (if keep then a::rev else rev) []) := by
  cases keep <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,pull,save,retain,go,Function.update] <;>
    funext k <;> cases k <;> rfl
set_option linter.unusedSimpArgs false in
private theorem marker_false (keep passed : Bool) (source ix saved rev : List Bool) (r : Register) :
    TM2.step machine (cfg (some (.marker keep passed)) r (false::source) ix saved rev [])=
      some (cfg (some (.head passed)) (some false) source ix (false::saved)
        (if keep then false::rev else rev) []) := by
  cases keep <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,pull,save,retain,go,Function.update] <;>
    funext k <;> cases k <;> rfl

theorem field_run (keep passed : Bool) (word source ix saved rev : List Bool) (r : Register) :
    Ticks (TM2.step machine) (2*word.length+1)
      (cfg (some (.marker keep passed)) r (CoeffLoad.bitField word++source) ix saved rev [])
      (cfg (some (.head passed)) (some false) source ix
        ((CoeffLoad.bitField word).reverse++saved)
        (if keep then (CoeffLoad.bitField word).reverse++rev else rev) []) := by
  induction word generalizing saved rev r with
  | nil=>simpa [CoeffLoad.bitField] using ticks_one (marker_false keep passed source ix saved rev r)
  | cons a word ih=>
    have h₁:=marker_true keep passed (a::(CoeffLoad.bitField word++source)) ix saved rev r
    have h₂:=bit_step keep passed a (CoeffLoad.bitField word++source) ix (true::saved)
      (if keep then true::rev else rev)
    have h₃:=ih (a::true::saved) (if keep then a::(if keep then true::rev else rev) else
      (if keep then true::rev else rev)) (some a)
    have ht:=Ticks.cons h₁ (Ticks.cons h₂ h₃)
    rw [show 2*(a::word).length+1=(2*word.length+1)+1+1 by simp;omega]
    cases keep <;> simpa [CoeffLoad.bitField,List.reverse_cons,List.append_assoc] using ht

theorem prefix_run (ws : List (List Bool)) (source saved rev : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) ((records ws).length+ws.length)
      (cfg (some (.head false)) r (records ws++source) (List.replicate ws.length false) saved rev [])
      (cfg (some (.head false)) r' source [] ((records ws).reverse++saved)
        ((records ws).reverse++rev) []) := by
  induction ws generalizing r saved rev with
  | nil=>exact ⟨r,.nil _⟩
  | cons word ws ih=>
    let tail:=records ws++source
    have h₁:=ticks_one (begin_before (CoeffLoad.bitField word++tail) (false::List.replicate ws.length false) saved rev r)
    have h₂:=ticks_one (choose_keep (CoeffLoad.bitField word++tail) (List.replicate ws.length false) (true::saved) rev)
    have h₃:=field_run true false word tail (List.replicate ws.length false) (true::saved) (true::rev) (some false)
    obtain ⟨r',h₄⟩:=ih ((record word).reverse++saved) ((record word).reverse++rev) (some false)
    have h₃' : Ticks (TM2.step machine) (2*word.length+1)
      (cfg (some (.marker true false)) (some false) (CoeffLoad.bitField word++tail)
        (List.replicate ws.length false) (true::saved) (true::rev) [])
      (cfg (some (.head false)) (some false) tail (List.replicate ws.length false)
        ((record word).reverse++saved) ((record word).reverse++rev) []) := by
      simpa [record,List.reverse_cons,List.append_assoc] using h₃
    have ht:=ticks_join (ticks_join (ticks_join h₁ h₂) h₃') h₄
    refine ⟨r',?_⟩
    have hlen : (record word).length=2*word.length+2 := by
      simp [record,ScorePacket.bitField_length]
    rw [show (records (word::ws)).length+(word::ws).length=
      1+1+(2*word.length+1)+((records ws).length+ws.length) by
        simp only [records,List.flatMap_cons,List.length_append,List.length_cons,hlen];omega]
    simpa [records,record,tail,List.reverse_append,List.reverse_cons,List.append_assoc,List.replicate_succ] using ht

theorem skip_one (word source saved rev : List Bool) (r : Register) :
    Ticks (TM2.step machine) (2*word.length+3)
      (cfg (some (.head false)) r (record word++source) [] saved rev [])
      (cfg (some (.head true)) (some false) source [] ((record word).reverse++saved) rev []) := by
  have h₁:=ticks_one (begin_before (CoeffLoad.bitField word++source) [] saved rev r)
  have h₂:=ticks_one (choose_skip (CoeffLoad.bitField word++source) (true::saved) rev)
  have h₃:=field_run false true word source [] (true::saved) rev none
  rw [show 2*word.length+3=1+1+(2*word.length+1) by omega]
  simpa [record,List.reverse_cons,List.append_assoc] using ticks_join (ticks_join h₁ h₂) h₃

theorem suffix_run (ws : List (List Bool)) (source saved rev : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) (records ws).length
      (cfg (some (.head true)) r (records ws++source) [] saved rev [])
      (cfg (some (.head true)) r' source [] ((records ws).reverse++saved)
        ((records ws).reverse++rev) []) := by
  induction ws generalizing r saved rev with
  | nil=>exact ⟨r,.nil _⟩
  | cons word ws ih=>
    let tail:=records ws++source
    have h₁:=ticks_one (begin_after (CoeffLoad.bitField word++tail) saved rev r)
    have h₂:=field_run true true word tail [] (true::saved) (true::rev) (some true)
    obtain ⟨r',h₃⟩:=ih ((record word).reverse++saved) ((record word).reverse++rev) (some false)
    have h₂' : Ticks (TM2.step machine) (2*word.length+1)
      (cfg (some (.marker true true)) (some true) (CoeffLoad.bitField word++tail) []
        (true::saved) (true::rev) [])
      (cfg (some (.head true)) (some false) tail [] ((record word).reverse++saved)
        ((record word).reverse++rev) []) := by
      simpa [record,List.reverse_cons,List.append_assoc] using h₂
    refine ⟨r',?_⟩
    have hlen : (record word).length=2*word.length+2 := by
      simp [record,ScorePacket.bitField_length]
    rw [show (records (word::ws)).length=1+(2*word.length+1)+(records ws).length by
      simp only [records,List.flatMap_cons,List.length_append,hlen];omega]
    simpa [records,record,tail,List.reverse_append,List.reverse_cons,List.append_assoc] using
      ticks_join (ticks_join h₁ h₂') h₃

set_option linter.unusedSimpArgs false in
private theorem end_header (saved rev : List Bool) (r : Register) :
    TM2.step machine (cfg (some (.head true)) r [false] [] saved rev [])=
      some (cfg (some .restore) (some false) [] [] (false::saved) (false::rev) []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pull,save,retain,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem restore_run (saved source rev : List Bool) (r : Register) :
    Ticks (TM2.step machine) (saved.length+1)
      (cfg (some .restore) r source [] saved rev [])
      (cfg (some .emit) none (saved.reverse++source) [] [] rev []) := by
  induction saved generalizing source r with
  | nil=>
    apply ticks_one
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  | cons a saved ih=>
    have h : TM2.step machine (cfg (some .restore) r source [] (a::saved) rev [])=
        some (cfg (some .restore) (some a) (a::source) [] saved rev []) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
      funext k;cases k <;> rfl
    exact (by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h (ih (a::source) (some a)))

set_option linter.unusedSimpArgs false in
theorem emit_run (rev source out : List Bool) (r : Register) :
    Ticks (TM2.step machine) (rev.length+2)
      (cfg (some .emit) r source [] [] rev out)
      (cfg none none source [] [] [] (rev.reverse++out)) := by
  induction rev generalizing out r with
  | nil=>
    have h₁ : TM2.step machine (cfg (some .emit) r source [] [] [] out)=
        some (cfg (some .done) none source [] [] [] out) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
    have h₂ : TM2.step machine (cfg (some .done) none source [] [] [] out)=
        some (cfg none none source [] [] [] out) := rfl
    exact Ticks.cons h₁ (ticks_one h₂)
  | cons a rev ih=>
    have h : TM2.step machine (cfg (some .emit) r source [] [] (a::rev) out)=
        some (cfg (some .emit) (some a) source [] [] rev (a::out)) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
      funext k;cases k <;> rfl
    exact (by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h (ih (a::out) (some a)))

def wire (ws : List (List Bool)) : List Bool := records ws++[false]

theorem encoded_remove (pre post : List (List Bool)) (word : List Bool) :
    let source:=wire (pre++word::post)
    let out:=wire (pre++post)
    ∃ n≤3*source.length+pre.length+5,
      Ticks (TM2.step machine) n
        (cfg (some (.head false)) none source (List.replicate pre.length false) [] [] [])
        (cfg none none source [] [] [] out) := by
  intro source out
  let tail:=records post++[false]
  obtain ⟨r₁,h₁⟩:=prefix_run pre (record word++tail) [] [] none
  simp only [List.append_nil] at h₁
  have h₂:=skip_one word tail (records pre).reverse (records pre).reverse r₁
  obtain ⟨r₃,h₃⟩:=suffix_run post [false] ((record word).reverse++(records pre).reverse)
    (records pre).reverse (some false)
  let saved:=(records post).reverse++((record word).reverse++(records pre).reverse)
  let rev:=(records post).reverse++(records pre).reverse
  have h₄:=ticks_one (end_header saved rev r₃)
  have hsave : (false::saved).reverse=source := by
    simp [saved,source,wire,records,List.flatMap_append,List.flatMap_cons,List.reverse_cons,List.reverse_append,List.append_assoc]
  have hrev : (false::rev).reverse=out := by
    simp [rev,out,wire,records,List.flatMap_append,List.reverse_cons,List.reverse_append,List.append_assoc]
  have h₅:=restore_run (false::saved) [] (false::rev) (some false)
  rw [List.append_nil,hsave] at h₅
  have h₆:=emit_run (false::rev) source [] none
  rw [List.append_nil,hrev] at h₆
  have hwire : records pre++(record word++tail)=source := by
    simp [source,wire,records,List.flatMap_append,List.flatMap_cons,List.append_assoc,tail]
  rw [hwire] at h₁
  have hfull:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) h₅) h₆
  refine ⟨_,?_,hfull⟩
  have hlen₁:(false::saved).length=source.length:=by rw [←hsave,List.length_reverse]
  have hlen₂:(false::rev).length=out.length:=by rw [←hrev,List.length_reverse]
  have hlen₃:source.length=(records pre).length+(2*word.length+2)+(records post).length+1:=by
    simp [source,wire,records,List.flatMap_append,List.flatMap_cons,record,ScorePacket.bitField_length]
    omega
  have hlen₄:out.length=(records pre).length+(records post).length+1:=by
    simp [out,wire,records,List.flatMap_append];omega
  rw [hlen₁,hlen₂]
  omega

theorem actual_denominators (w : ℕ) (pre post : List ℕ) (x : ℕ) :
    let source:=MultiplierProduct.wire w (pre++x::post)
    let out:=MultiplierProduct.wire w (pre++post)
    ∃ n≤3*source.length+pre.length+5,
      Ticks (TM2.step machine) n
        (cfg (some (.head false)) none source (List.replicate pre.length false) [] [] [])
        (cfg none none source [] [] [] out) := by
  simpa [wire,records,record,MultiplierProduct.wire,List.flatMap_map,List.map_append,Function.comp_apply] using
    encoded_remove (pre.map fun x=>(bits w x).reverse) (post.map fun x=>(bits w x).reverse) (bits w x).reverse

end SharpSparseBases.Algorithm.Binary.DenominatorSelect
