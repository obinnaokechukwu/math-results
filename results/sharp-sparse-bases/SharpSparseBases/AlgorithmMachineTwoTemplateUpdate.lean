module
public import SharpSparseBases.AlgorithmMachineTwoTemplateLower
public import SharpSparseBases.AlgorithmMachineTwoTemplateUpdateCore

/-! Actual six-owner H2 future-count template update. Decrement each
branch's unary factorial count and unary first cap by one physical pop,
then decrement its first marked binary query coordinate. All other
static template owners are exact and physically preserved. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTemplateUpdate
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoTemplateLower TwoCandidateCycle TwoCountJobs
variable {N R r p:ℕ} {Z:Fin 0→Type}
theorem both_exact (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):
    lower true (width N B) l k (lower false (width N B) l k (template T k B (l+1) pre hR hr))=
      template T k B l pre hR hr:=by
  funext j
  unfold lower
  by_cases q1:j=queryBank true
  · subst j;rw [Function.update_self,query_exact]
  · rw [Function.update_of_ne q1]
    by_cases c1:j=capBank true
    · subst j;rw [Function.update_self,cap_exact]
    · rw [Function.update_of_ne c1]
      by_cases e1:j=ellBank true
      · subst j;rw [Function.update_self,ell_exact]
      · rw [Function.update_of_ne e1]
        by_cases q0:j=queryBank false
        · subst j;rw [Function.update_self,query_exact]
        · rw [Function.update_of_ne q0]
          by_cases c0:j=capBank false
          · subst j;rw [Function.update_self,cap_exact]
          · rw [Function.update_of_ne c0]
            by_cases e0:j=ellBank false
            · subst j;rw [Function.update_self,ell_exact]
            · rw [Function.update_of_ne e0]
              apply unaffected T k B (l+1) l pre hR hr j
              · intro b;cases b <;> assumption
              · intro b;cases b <;> assumption
              · intro b;cases b <;> assumption

theorem actual_lower (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hl:l+1≤B):
    ∃ t≤8*width N B+15,Ticks (TM2.step machine) t (cfg (.ell false) (template T k B (l+1) pre hR hr))
      ⟨none,none,owners (template T k B l pre hR hr)⟩:=by
  let w:=width N B
  let s:=template T k B (l+1) pre hR hr
  have hfit:l+1<2^w:=by have h:=width_fit N B hN;have hpow:=pow_two_ge_succ w;omega
  obtain ⟨t,ht,h1⟩:=one_side false w l k s hfit (ell_exact false T k B (l+1) pre hR hr)
    (cap_exact false T k B (l+1) pre hR hr) (query_exact false T k B (l+1) pre hR hr)
  let s1:=lower false w l k s
  have he:s1 (ellBank true)=List.replicate (l+1) true:=by
    unfold s1 lower;rw [Function.update_of_ne (distinct true false).2.1,Function.update_of_ne (distinct true false).1,
      Function.update_of_ne sideDistinct.1.symm];exact ell_exact true T k B (l+1) pre hR hr
  have hc:s1 (capBank true)=OdometerInit.capsWire ((l+1)::tailCaps true k):=by
    unfold s1 lower;rw [Function.update_of_ne (distinct true false).2.2,Function.update_of_ne sideDistinct.2.1.symm,
      Function.update_of_ne (distinct false true).1.symm];exact cap_exact true T k B (l+1) pre hR hr
  have hq:s1 (queryBank true)=AddressPair.degreeSingle w ((l+1)::tailCaps true k):=by
    unfold s1 lower;rw [Function.update_of_ne sideDistinct.2.2.symm,Function.update_of_ne (distinct false true).2.2.symm,
      Function.update_of_ne (distinct false true).2.1.symm];exact query_exact true T k B (l+1) pre hR hr
  obtain ⟨u,hu,h2⟩:=one_side true w l k s1 hfit he hc hq
  rw [show lower true w l k s1=template T k B l pre hR hr from both_exact T k B l pre hR hr] at h2
  refine ⟨t+u+1,by change t≤4*width N B+7 at ht;change u≤4*width N B+7 at hu;omega,ticks_join (ticks_join h1 h2) (ticks_one rfl)⟩
end SharpSparseBases.Algorithm.Binary.TwoTemplateUpdate
