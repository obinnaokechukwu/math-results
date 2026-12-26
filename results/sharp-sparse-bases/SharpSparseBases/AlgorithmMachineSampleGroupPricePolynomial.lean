module
public import SharpSparseBases.AlgorithmMachineSampleGroupAttemptUniform
public import SharpSparseBases.AlgorithmMachineGridChoosePolynomial
public import SharpSparseBases.AlgorithmMachineGridNumericPolynomial
import Mathlib.Tactic
import Lean.Expr
import Lean.Meta
import Lean.Elab.Tactic
/-! Explicit existential polynomial bounds for the actual per-group
stack clock. Fixed arity controls and finite inventory sizes are
constants; all numeric width/size operands are source bounds. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
open GridPrep
noncomputable section
def Poly1 (f:ℕ→ℕ):Prop:=∃ C k:ℕ,∀ W,f W≤C*(W+1)^k
theorem p_const (C:ℕ):Poly1 (fun _=>C):=⟨C,0,by intro W;simp⟩
theorem p_id:Poly1 id:=⟨1,1,by intro W;simp⟩
theorem p_le {f g:ℕ→ℕ} (h:Poly1 g) (hfg:∀W,f W≤g W):Poly1 f:=by
  obtain ⟨C,k,h⟩:=h
  exact ⟨C,k,fun W=>(hfg W).trans (h W)⟩
theorem p_add {f g:ℕ→ℕ} (hf:Poly1 f) (hg:Poly1 g):Poly1 (fun W=>f W+g W):=by
  obtain ⟨C,k,hc⟩:=hf
  obtain ⟨D,l,hd⟩:=hg
  refine ⟨C+D,k+l,fun W=>?_⟩
  have hf':f W≤C*(W+1)^(k+l):=(hc W).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hg':g W≤D*(W+1)^(k+l):=(hd W).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  change f W+g W≤_
  rw [Nat.add_mul];omega
theorem p_mul {f g:ℕ→ℕ} (hf:Poly1 f) (hg:Poly1 g):Poly1 (fun W=>f W*g W):=by
  obtain ⟨C,k,hc⟩:=hf
  obtain ⟨D,l,hd⟩:=hg
  refine ⟨C*D,k+l,fun W=>?_⟩
  exact (Nat.mul_le_mul (hc W) (hd W)).trans_eq (by rw [pow_add];ring)
theorem p_pow {f:ℕ→ℕ} (hf:Poly1 f) (n:ℕ):Poly1 (fun W=>(f W)^n):=by
  obtain ⟨C,k,hc⟩:=hf
  exact ⟨C^n,k*n,fun W=>(Nat.pow_le_pow_left (hc W) n).trans_eq (by rw [mul_pow,pow_mul])⟩
theorem p_max {f g:ℕ→ℕ} (hf:Poly1 f) (hg:Poly1 g):Poly1 (fun W=>max (f W) (g W)):=
  p_le (p_add hf hg) (fun W=>by omega)
theorem p_sub {f g:ℕ→ℕ} (hf:Poly1 f):Poly1 (fun W=>f W-g W):=
  p_le hf (fun _=>Nat.sub_le ..)
theorem p_div {f g:ℕ→ℕ} (hf:Poly1 f):Poly1 (fun W=>f W/g W):=
  p_le hf (fun _=>Nat.div_le_self ..)
theorem p_min {f g:ℕ→ℕ} (hf:Poly1 f):Poly1 (fun W=>min (f W) (g W)):=
  p_le hf (fun _=>min_le_left ..)
theorem p_comp {f:ℕ→ℕ→ℕ} (hf:Poly f) {g h:ℕ→ℕ} (hg:Poly1 g) (hh:Poly1 h):
    Poly1 (fun W=>f (g W) (h W)):=by
  obtain ⟨C,k,hf⟩:=hf
  exact p_le (p_mul (p_const C) (p_pow (p_add (p_add hg hh) (p_const 1)) k)) (fun W=>hf (g W) (h W))
end
/-! A local proof-producing arithmetic tactic. It only recursively
constructs applications of the preceding proved polynomial closure
lemmas; named definitions are unfolded, never evaluated as an oracle. -/
open Lean Meta Elab Tactic in
private meta partial def polyTerm (memo:IO.Ref (Std.HashMap Expr Expr)) (x e:Expr):MetaM Expr:=do
  let e:=(←instantiateMVars e).consumeMData.headBeta.consumeMData
  if let some p:=(←memo.get)[e]? then return p
  let p← build memo x e
  memo.modify fun m=>m.insert e p
  return p
where
  build (memo:IO.Ref (Std.HashMap Expr Expr)) (x e:Expr):MetaM Expr:=do
    if !e.containsFVar x.fvarId! then
      return mkApp (mkConst ``p_const) e
    if e==x then return mkConst ``p_id
    if let .letE _ _ val body _:=e then
      return ←polyTerm memo x (body.instantiate1 val)
    let args:=e.getAppArgs
    let name:=e.getAppFn.constName?
    let op:=name.getD Name.anonymous
    let binary := fun (thm:Name) (both:Bool)=>do
      let a:=args[args.size-2]!
      let b:=args[args.size-1]!
      let fa←mkLambdaFVars #[x] a
      let fb←mkLambdaFVars #[x] b
      let pa←polyTerm memo x a
      if both then
        let pb←polyTerm memo x b
        return mkAppN (mkConst thm) #[fa,fb,pa,pb]
      else
        return mkAppN (mkConst thm) #[fa,fb,pa]
    if op==``HAdd.hAdd || op==``Nat.add || op==``Add.add then return ←binary ``p_add true
    if op==``HMul.hMul || op==``Nat.mul || op==``Mul.mul then return ←binary ``p_mul true
    if op==``Max.max || op==``Nat.max then return ←binary ``p_max true
    if op==``HSub.hSub || op==``Nat.sub || op==``Sub.sub then return ←binary ``p_sub false
    if op==``HDiv.hDiv || op==``Nat.div || op==``Div.div then return ←binary ``p_div false
    if op==``Min.min || op==``Nat.min then return ←binary ``p_min false
    if op==``HPow.hPow || op==``Nat.pow || op==``Pow.pow then
      let a:=args[args.size-2]!
      let b:=args[args.size-1]!
      if b.containsFVar x.fvarId! then throwError "variable exponent in polynomial clock: {e}"
      let fa←mkLambdaFVars #[x] a
      let pa←polyTerm memo x a
      return mkAppN (mkConst ``p_pow) #[fa,pa,b]
    if op==``Nat.succ then
      let a:=args[0]!
      let fa←mkLambdaFVars #[x] a
      let pa←polyTerm memo x a
      let one:=mkNatLit 1
      let fc←mkLambdaFVars #[x] one
      return mkAppN (mkConst ``p_add) #[fa,fc,pa,mkApp (mkConst ``p_const) one]
    if let some e'←unfoldDefinition? e true then
      if e' != e then return ←polyTerm memo x e'
    throwError "unrecognized scalar expression in polynomial clock ({op}): {repr e}"
open Lean Meta Elab Tactic in
elab "sample_poly" : tactic=>withMainContext do
  let goal←getMainGoal
  let ty←goal.getType
  let f:=ty.getAppArgs.back!
  let memo←IO.mkRef ({} : Std.HashMap Expr Expr)
  let proof←lambdaTelescope f fun xs e=>do
    if xs.size != 1 then
      withLocalDeclD `W (mkConst ``Nat) fun x=>polyTerm memo x (mkApp f x)
    else polyTerm memo xs[0]! e
  closeMainGoal `sample_poly proof

noncomputable section
theorem numeric_poly (d:ℕ):Poly1 (numericP d):=by
  unfold numericP GridNumericGuard.uniformV
  apply p_comp (GridNumericGuard.budget_poly d) _ p_id
  sample_poly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem threshold_poly (d:ℕ):Poly1 (fun W=>WeightedThresholdMaster.clockP W (d*W)):=by
  sample_poly

theorem group_input_poly (d:ℕ):Poly1 (fun W=>WeightedGroup.inputP d W W W 0):=by
  sample_poly
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem provision_poly (d:ℕ):Poly1 (GridProvision.provisionP d):=by
  sample_poly
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem projection_poly (d:ℕ):Poly1 (GridFinalProjection.clockP d):=by
  sample_poly

theorem chosen_clock_poly (d:ℕ):Poly1 (fun W=>GridChosenProvision.clockP d (a d) W W W):=by
  unfold GridChosenProvision.clockP
  exact p_add (p_add (p_add (p_comp (GridPrep.price_poly d (a d)) p_id p_id) (provision_poly d)) (projection_poly (d+2))) (p_const 2)
theorem mid_poly (d:ℕ):Poly1 (fun W=>d*GridMiddleMaskLoop.axisP W+1):=by sample_poly
theorem scan_poly:Poly1 (fun W=>2*W^2+3):=by sample_poly
theorem group_clock_poly (d:ℕ):Poly1 (fun W=>WeightedGroup.clockP d (a d) W W W (d*W)):=by
  unfold WeightedGroup.clockP
  exact p_add (p_add (p_add (p_add (p_add (chosen_clock_poly d) (mid_poly d)) scan_poly) (p_const 2)) (threshold_poly d)) (p_const 1)
theorem group_poly (d:ℕ):Poly1 (groupP d):=by
  let hL:=group_input_poly d
  let hT:=group_clock_poly d
  unfold groupP WeightedGroupProvision.priceP WeightedGroupProvision.clearClock
  exact p_add (p_add (p_mul (p_const (WeightedGroupProvision.D d)) (p_add (p_mul (p_const 2) hL) (p_const 4))) (p_const 2))
    (p_add (p_add hT (p_mul (p_const (Fintype.card (WeightedGroup.Bank d (a d))))
      (p_add (p_add hL (p_mul (p_const 6) hT)) (p_const 1)))) (p_const 2))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem class_poly (d:ℕ):Poly1 (SampleClassPark.priceP d):=by sample_poly
theorem other_stage_poly (d:ℕ):Poly1 (fun W=>(3*W+4+1+W*(W+2)+2+1+W+3)+
    (Fintype.card (SampleShapeWords.Field d)*(2*W+3)+1)+(5*W+4*W+12)):=by sample_poly
theorem stage_poly (d:ℕ):Poly1 (fun W=>stageBudget d W (numericP d W) (groupP d W)):=by
  have h:Poly1 (fun W=>SampleClassPark.priceP d W+1+((3*W+4+1+W*(W+2)+2+1+W+3)+
    (Fintype.card (SampleShapeWords.Field d)*(2*W+3)+1)+(5*W+4*W+12))+numericP d W+1+groupP d W):=
    p_add (p_add (p_add (p_add (p_add (class_poly d) (p_const 1)) (other_stage_poly d)) (numeric_poly d)) (p_const 1)) (group_poly d)
  apply p_le h
  intro W
  unfold stageBudget
  omega

theorem price_poly (d:ℕ):∃ C k:ℕ,∀ W,priceP d W≤C*(W+1)^k:=by
  change Poly1 (priceP d)
  unfold priceP clearClock
  have h:=stage_poly d
  exact p_add (p_add h (p_mul (p_const (Fintype.card (Bank d))) (p_add (p_mul h (p_const (calls d))) (p_const 1)))) (p_const 2)

end
end SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
