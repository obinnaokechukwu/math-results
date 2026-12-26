module
public import SharpSparseBases.AlgorithmMachineDescriptorTupleOrder
public import SharpSparseBases.AlgorithmMachineDescriptorHitLoop
public import SharpSparseBases.AlgorithmMachineDescriptorPairedLoop
import Mathlib.Tactic

/-! Actual odometer rank-stream typed interpretation. Every generated
rank is decoded in source natural field order; records are the literal
same bytes expected by the physical tuple parser. The reverse traversal
is a permutation of all literal descriptors with no missing or repeated
ones. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorCanonicalRanks
open DescriptorRanks DescriptorEnumeration
abbrev PenaltyTuple (R B N:ℕ):Type:=Fin R×Fin B×Fin B×Fin N×Fin N
def hitDecode {R:ℕ} (d:∀q,Fin (hitRad R q)):Fin R:=d 0
def pairedDecode {R C:ℕ} (d:∀q,Fin (pairedRad R C q)):DescriptorPairedLoop.Triple R C:=
  (d 2,d 1,d 0)
def penaltyDecode {R B N:ℕ} (d:∀q,Fin (penaltyRad R B N q)):PenaltyTuple R B N:=
  (d 4,d 3,d 2,d 1,d 0)
def penaltyTuple {R B N:ℕ} (p:PenaltyTuple R B N):Fin 5→ℕ:=
  ![p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.1.val,p.2.2.2.2.val]
theorem hit_inverse {R:ℕ}:Function.LeftInverse (@hitDigits R) (@hitDecode R):=by
  intro d;funext q;fin_cases q;rfl
theorem paired_inverse {R C:ℕ}:Function.LeftInverse (fun p:DescriptorPairedLoop.Triple R C=>pairedDigits p.1 p.2.1 p.2.2) (@pairedDecode R C):=by
  intro d;funext q;fin_cases q <;> rfl
theorem penalty_inverse {R B N:ℕ}:Function.LeftInverse (fun p:PenaltyTuple R B N=>penaltyDigits p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (@penaltyDecode R B N):=by
  intro d;funext q;fin_cases q <;> rfl
theorem hit_surj {R:ℕ}:Function.Surjective (@hitDecode R):=by intro x;exact ⟨hitDigits x,rfl⟩
theorem paired_surj {R C:ℕ}:Function.Surjective (@pairedDecode R C):=by
  rintro ⟨c,x,y⟩;exact ⟨pairedDigits c x y,rfl⟩
theorem penalty_surj {R B N:ℕ}:Function.Surjective (@penaltyDecode R B N):=by
  rintro ⟨x,i,j,a,d⟩;exact ⟨penaltyDigits x i j a d,rfl⟩
def hits (R:ℕ) (hr:∀ q,0<hitRad R q):List (Fin R):=
  (tuples (hitRad R) hr).map hitDecode
def pairs (R C:ℕ) (hr:∀q,0<pairedRad R C q):List (DescriptorPairedLoop.Triple R C):=
  (tuples (pairedRad R C) hr).map pairedDecode
def penalties (R B N:ℕ) (hr:∀q,0<penaltyRad R B N q):List (PenaltyTuple R B N):=
  (tuples (penaltyRad R B N) hr).map penaltyDecode

theorem decoded_perm {K:ℕ} (r:Fin K→ℕ) (hr:∀ q,0<r q) {α:Type}
    (decode:(∀q,Fin (r q))→α) (hinj:Function.Injective decode) (hs:Function.Surjective decode)
    (xs:List α) (hn:xs.Nodup) (hm:∀x,x∈xs):
    ((tuples r hr).map decode).reverse.Perm xs:=by
  have hnd:((tuples r hr).map decode).reverse.Nodup:=by
    rw [List.nodup_reverse]
    exact (tuples_nodup r hr).map hinj
  apply (List.perm_ext_iff_of_nodup hnd hn).mpr
  intro x
  refine ⟨fun _=>hm x,?_⟩
  intro _
  obtain ⟨q,rfl⟩:=hs x
  rw [List.mem_reverse]
  exact List.mem_map.mpr ⟨q,tuples_mem r hr q,rfl⟩

theorem hit_bytes (R:ℕ) (hr:∀q,0<hitRad R q):
    UnaryTupleLoop.emitN (fun m=>UnaryTupleEmit.payload (LocalOdometer.iterate (LocalOdometer.initialState (hitRad R)) m).1)
      0 (LocalOdometer.capacity (LocalOdometer.initialState (hitRad R))) [false]=
      DescriptorTupleLoop.wire ((hits R hr).map DescriptorHitLoop.tuple):=by
  rw [actual_wire (hitRad R) hr [false]]
  unfold DescriptorTupleLoop.wire hits
  simp only [List.flatMap_map,List.map_map,Function.comp_apply]
  congr 1
theorem paired_bytes (R C:ℕ) (hr:∀q,0<pairedRad R C q):
    UnaryTupleLoop.emitN (fun m=>UnaryTupleEmit.payload (LocalOdometer.iterate (LocalOdometer.initialState (pairedRad R C)) m).1)
      0 (LocalOdometer.capacity (LocalOdometer.initialState (pairedRad R C))) [false]=
      DescriptorTupleLoop.wire ((pairs R C hr).map DescriptorPairedLoop.tuple):=by
  rw [actual_wire (pairedRad R C) hr [false]]
  unfold DescriptorTupleLoop.wire pairs
  simp only [List.flatMap_map,List.map_map,Function.comp_apply]
  congr 1
theorem penalty_bytes (R B N:ℕ) (hr:∀q,0<penaltyRad R B N q):
    UnaryTupleLoop.emitN (fun m=>UnaryTupleEmit.payload (LocalOdometer.iterate (LocalOdometer.initialState (penaltyRad R B N)) m).1)
      0 (LocalOdometer.capacity (LocalOdometer.initialState (penaltyRad R B N))) [false]=
      DescriptorTupleLoop.wire ((penalties R B N hr).map penaltyTuple):=by
  rw [actual_wire (penaltyRad R B N) hr [false]]
  unfold DescriptorTupleLoop.wire penalties
  simp only [List.flatMap_map,List.map_map,Function.comp_apply]
  congr 1

def canonicalHits (R:ℕ):List (Fin R):=List.ofFn id
def canonicalPairs (R C:ℕ):List (DescriptorPairedLoop.Triple R C):=
  (List.ofFn fun c:Fin C=>(List.ofFn fun x:Fin R=>List.ofFn fun y:Fin R=>(c,x,y)).flatten).flatten
def canonicalPenalties (R B N:ℕ):List (PenaltyTuple R B N):=
  (List.ofFn fun x:Fin R=>(List.ofFn fun i:Fin B=>(List.ofFn fun j:Fin B=>(List.ofFn fun a:Fin N=>
    List.ofFn fun d:Fin N=>(x,i,j,a,d)).flatten).flatten).flatten).flatten
theorem canonicalHits_complete (R:ℕ) (x:Fin R):x∈canonicalHits R:=List.mem_ofFn.mpr ⟨x,rfl⟩
theorem canonicalPairs_complete (R C:ℕ) (p:DescriptorPairedLoop.Triple R C):p∈canonicalPairs R C:=by
  rcases p with ⟨c,x,y⟩
  unfold canonicalPairs
  exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨c,rfl⟩,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨x,rfl⟩,List.mem_ofFn.mpr ⟨y,rfl⟩⟩⟩
theorem canonicalPenalties_complete (R B N:ℕ) (p:PenaltyTuple R B N):p∈canonicalPenalties R B N:=by
  rcases p with ⟨x,i,j,a,d⟩
  unfold canonicalPenalties
  exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨x,rfl⟩,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,
    List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨a,rfl⟩,List.mem_ofFn.mpr ⟨d,rfl⟩⟩⟩⟩⟩
theorem canonicalHits_nodup (R:ℕ):(canonicalHits R).Nodup:=by
  exact List.nodup_ofFn.mpr Function.injective_id

-- Cardinality and exhaustive membership force no duplicates.
theorem canonicalPairs_nodup (R C:ℕ):(canonicalPairs R C).Nodup:=by
  have hc:(canonicalPairs R C).toFinset=Finset.univ:=by
    ext p;simp [canonicalPairs_complete]
  apply (Multiset.coe_nodup (l:=canonicalPairs R C)).mp
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change (canonicalPairs R C).toFinset.card=(canonicalPairs R C).length
  rw [hc,Finset.card_univ]
  simp [canonicalPairs,List.length_flatten,List.map_ofFn,Function.comp_def,Fintype.card_prod,Fintype.card_fin]
theorem canonicalPenalties_nodup (R B N:ℕ):(canonicalPenalties R B N).Nodup:=by
  have hc:(canonicalPenalties R B N).toFinset=Finset.univ:=by
    ext p;simp [canonicalPenalties_complete]
  apply (Multiset.coe_nodup (l:=canonicalPenalties R B N)).mp
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change (canonicalPenalties R B N).toFinset.card=(canonicalPenalties R B N).length
  rw [hc,Finset.card_univ]
  simp [canonicalPenalties,List.length_flatten,List.map_ofFn,Function.comp_def,Fintype.card_prod,Fintype.card_fin]
theorem hit_perm (R:ℕ) (hr:∀q,0<hitRad R q):
    (hits R hr).reverse.Perm (canonicalHits R):=
  decoded_perm _ hr hitDecode hit_inverse.injective hit_surj _ (canonicalHits_nodup R) (canonicalHits_complete R)
theorem paired_perm (R C:ℕ) (hr:∀q,0<pairedRad R C q):
    (pairs R C hr).reverse.Perm (canonicalPairs R C):=
  decoded_perm _ hr pairedDecode paired_inverse.injective paired_surj _ (canonicalPairs_nodup R C) (canonicalPairs_complete R C)
theorem penalty_perm (R B N:ℕ) (hr:∀q,0<penaltyRad R B N q):
    (penalties R B N hr).reverse.Perm (canonicalPenalties R B N):=
  decoded_perm _ hr penaltyDecode penalty_inverse.injective penalty_surj _ (canonicalPenalties_nodup R B N) (canonicalPenalties_complete R B N)
end SharpSparseBases.Algorithm.Binary.DescriptorCanonicalRanks
