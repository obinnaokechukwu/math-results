module
public import SharpSparseBases.AlgorithmTopRows
import Mathlib.Tactic
/-! The source stable descending row order equals a finite descending
unary score bucket scan. This gives a polynomial physical implementation
without needing a comparison-sort oracle; equal-score rows retain the
original increasing row order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotBucketOrder
open SharpSparseBases.Algorithm
open scoped List

def eligible {R:ℕ} (p:Fin R):List (Fin R):=
  (List.ofFn fun x:Fin R=>x).filter (·≠p)

def bucket {R:ℕ} (score:Fin R→ℕ) (q:ℕ) (rows:List (Fin R)):List (Fin R):=
  rows.filter (fun x=>score x=q)

def buckets {R:ℕ} (score:Fin R→ℕ) (rows:List (Fin R)):ℕ→List (Fin R)
  | 0=>bucket score 0 rows
  | n+1=>bucket score (n+1) rows++buckets score rows n

theorem bucket_stable {R:ℕ} (score:Fin R→ℕ) (p:Fin R) (q:ℕ):
    bucket score q (rowOrder score p)=bucket score q (eligible p):=by
  let cmp:=fun x y:Fin R=>decide (score y≤score x)
  have htrans:∀a b c:Fin R,cmp a b→cmp b c→cmp a c:=by
    intro a b c h1 h2
    exact decide_eq_true (le_trans (of_decide_eq_true h2) (of_decide_eq_true h1))
  have htotal:∀a b:Fin R,cmp a b||cmp b a:=by
    intro a b
    rcases le_total (score a) (score b) with h|h <;> simp [cmp,h]
  have hsort:(bucket score q (eligible p)).Pairwise (fun a b=>cmp a b):=by
    rw [List.pairwise_iff_forall_sublist]
    intro a b h
    have ha:a∈bucket score q (eligible p):=h.subset (by simp)
    have hb:b∈bucket score q (eligible p):=h.subset (by simp)
    simp [bucket] at ha hb
    exact decide_eq_true (by omega)
  have hsub:(bucket score q (eligible p)) <+ eligible p:=List.filter_sublist
  have hh:=List.sublist_mergeSort htrans htotal hsort hsub
  change bucket score q (eligible p) <+ rowOrder score p at hh
  have hfiltered:=hh.filter (fun x=>decide (score x=q))
  have hself:bucket score q (bucket score q (eligible p))=bucket score q (eligible p):=by simp [bucket,List.filter_filter]
  change bucket score q (bucket score q (eligible p)) <+ bucket score q (rowOrder score p) at hfiltered
  rw [hself] at hfiltered
  have hp:(rowOrder score p).Perm (eligible p):=List.mergeSort_perm _ _
  have hl: (bucket score q (rowOrder score p)).length=(bucket score q (eligible p)).length :=
    (hp.filter (fun x=>decide (score x=q))).length_eq
  exact (hfiltered.eq_of_length (by omega)).symm

theorem rowOrder_sorted {R:ℕ} (score:Fin R→ℕ) (p:Fin R):
    (rowOrder score p).Pairwise (fun x y=>score y≤score x):=by
  have hh:(rowOrder score p).Pairwise (fun x y=>decide (score y≤score x)):=by
    unfold rowOrder
    apply List.pairwise_mergeSort
    · intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab))
    · intro a b
      rcases le_total (score a) (score b) with h|h <;> simp [h]
  exact hh.imp (fun h=>of_decide_eq_true h)

theorem sorted_split {R:ℕ} (score:Fin R→ℕ) (rows:List (Fin R)) (n:ℕ)
    (hs:rows.Pairwise (fun x y=>score y≤score x)) (hb:∀x∈rows,score x≤n):
    rows=bucket score n rows++rows.filter (fun x=>score x<n):=by
  induction rows with
  | nil=>rfl
  | cons x xs ih=>
    have hx:=hb x (by simp)
    have htail:∀y∈xs,score y≤n:=fun y hy=>hb y (by simp [hy])
    by_cases he:score x=n
    · rw [show bucket score n (x::xs)=x::bucket score n xs by simp [bucket,he],
        show (x::xs).filter (fun y=>score y<n)=xs.filter (fun y=>score y<n) by simp [he]]
      exact congrArg (x::·) (ih hs.tail htail)
    · have hlt:score x<n:=by omega
      have hall:∀y∈x::xs,score y<n:=by
        intro y hy;rcases List.mem_cons.mp hy with rfl|hy
        · exact hlt
        · exact lt_of_le_of_lt (List.rel_of_pairwise_cons hs hy) hlt
      have H:bucket score n (x::xs)=[]:=by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        have hh:=hall y hy
        simp [show score y≠n by omega]
      rw [H,List.nil_append,List.filter_eq_self.mpr (fun y hy=>decide_eq_true (hall y hy))]

theorem sorted_buckets {R:ℕ} (score:Fin R→ℕ) (rows:List (Fin R)) (n:ℕ)
    (hs:rows.Pairwise (fun x y=>score y≤score x)) (hb:∀x∈rows,score x≤n):
    buckets score rows n=rows:=by
  induction n generalizing rows with
  | zero=>
    unfold buckets bucket
    exact List.filter_eq_self.mpr (fun x hx=>decide_eq_true (by have:=hb x hx;omega))
  | succ n ih=>
    let rest:=rows.filter (fun x=>score x<n+1)
    have hr:∀x∈rest,score x≤n:=by
      intro x hx
      have hh:score x<n+1:=of_decide_eq_true (List.mem_filter.mp hx).2
      omega
    have hsort:rest.Pairwise (fun x y=>score y≤score x):=hs.sublist List.filter_sublist
    have hbuck:∀q≤n,bucket score q rows=bucket score q rest:=by
      intro q hq
      simp only [bucket,rest,List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases he:score x=q <;> simp [he];omega
    have H:∀q≤n,buckets score rows q=buckets score rest q:=by
      intro q hq
      induction q with
      | zero=>exact hbuck 0 (by omega)
      | succ q ih=>rw [buckets,buckets,hbuck _ hq,ih (by omega)]
    rw [buckets,H n (by omega),ih rest hsort hr]
    exact (sorted_split score rows (n+1) hs hb).symm

theorem source_bucket_order {R:ℕ} (score:Fin R→ℕ) (p:Fin R) (N:ℕ) (hN:∀x,score x≤N):
    buckets score (eligible p) N=rowOrder score p:=by
  have H:∀n,buckets score (eligible p) n=buckets score (rowOrder score p) n:=by
    intro n
    induction n with
    | zero=>exact (bucket_stable score p 0).symm
    | succ n ih=>rw [buckets,buckets,bucket_stable,ih]
  rw [H]
  exact sorted_buckets score (rowOrder score p) N (rowOrder_sorted score p) (fun x _=>hN x)

end SharpSparseBases.Algorithm.Binary.PivotBucketOrder
