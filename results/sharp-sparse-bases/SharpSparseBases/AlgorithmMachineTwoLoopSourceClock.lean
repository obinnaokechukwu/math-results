module
public import SharpSparseBases.AlgorithmMachineTwoLoopClock
public import SharpSparseBases.AlgorithmMachineTwoWidthMajorant

/-! Full source table row loop clock. Each real job bound uses the
literal source table/prefix word sizes and the already proved uniform
polynomial packet length, not precomputed table coefficients. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoLoopSourceClock
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
open TwoLoopClock TwoTableLoopSource TwoCountJobs TwoTableJob
variable {N R r p:ℕ} {Z:Fin 0→Type}

theorem packet_size (fields:Fin 12→List Bool) (n:ℕ):
    FieldPacketWriter.size fields n≤(FieldPacketWriter.packetPrefix fields n).length+n:=by
  induction n with
  | zero=>simp [FieldPacketWriter.size,FieldPacketWriter.packetPrefix]
  | succ n ih=>
    rw [FieldPacketWriter.size_succ,FieldPacketWriter.prefix_succ]
    simp only [List.length_append,FieldPacket.bitField_length,List.length_reverse]
    omega

def jobBound (N r p w l table preLen P:ℕ):ℕ :=
  2*preLen+3+2*(3*table+5)+
    (TwoSourceClock.rowBound N r p w+N*TwoFactorRowsBounds.onePoly w l+5+P+12+4)+1

theorem actual_step_bounded (pair a:Bool) (X B V l k weight:ℕ)
    (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (out:List Bool) (hN:0<N) (hNX:N≤X) (hB:B≤X)
    (hf:∀ j,occurrenceCount pre j+l≤B) (hk:k≤B+1) (hV:width N B≤V) (hw:weight<2^V) (n:ℕ):
    let P:=RawScoreLoop.packetLimit (TwoWidthMajorant.base X+V)
    let W:=jobBound N r p (width N B) l (TwoTableRead.tableWire (TwoTableRead.sourceRows T)).length (prefixWire pre).length P
    ∃ t≤W,Ticks (TM2.step (TwoTableJob.machine pair a)) t
      ⟨some (.copy .take),none,TwoFrameRearm.refill pair (actualJobs pair a B V l k weight T pre hR hr out n)
        (template pair B V l k weight T pre hR hr) (state pair R r n).1⟩
      ⟨none,none,actualJobs pair a B V l k weight T pre hR hr out (n+1)⟩:=by
  intro P W
  have hl:l≤B:=by have h:=hf ⟨0,hN⟩;omega
  let x:=kindAt pair T hR hr n
  let xs:=raw l (occurrenceCount pre) x
  let fields:=staticFields (N:=N) pair B V l k weight
  let j:=job B V l k weight a (occurrenceCount pre) x
  have hfields:TwoJobPack.actualFields (width N B) l xs fields=j.fields:=by
    rw [show fields=rawFields B V l k weight x from static_fields_eq pair T hR hr n B V l k weight]
    exact fields_exact B V l k weight a (occurrenceCount pre) x
  have hsize:=packet_size j.fields 12
  rw [FieldPacketWriter.prefix_all] at hsize
  have hp:=RawScoreLoop.packet_bound j [1] (TwoWidthMajorant.base X+V)
    (TwoWidthMajorant.job_dims X B V l k weight a (occurrenceCount pre) x hNX hB hl hk)
    (valid_job B V l k weight a (occurrenceCount pre) x hN hf hk hV hw)
  have hlen:xs.length=N:=by
    dsimp [xs];cases x <;> simp [raw,TwoFactorRowsBounds.firstInputs,TwoFactorRowsBounds.pairInputs]
  have hbound:tableJobBound (width N B) l T pre xs fields≤W:=by
    unfold tableJobBound TwoSourceJob.sourceJobBound W jobBound
    rw [hlen,hfields]
    dsimp [P]
    omega
  rw [refill_source]
  cases pair
  · obtain ⟨t,ht,h⟩:=TwoTableJob.first_job_bounded a (width N B) l B T pre (xRank false hR hr n) (targetRank false hR hr n)
      (staticFields (N:=N) false B V l k weight) _ (width_fit N B hN) hf
    refine ⟨t,?_,h⟩
    exact ht.trans hbound
  · obtain ⟨t,ht,h⟩:=TwoTableJob.pair_job_bounded a (width N B) l B T pre (xRank true hR hr n) (yRank true hR hr n)
      (targetRank true hR hr n) (staticFields (N:=N) true B V l k weight) _ (width_fit N B hN) hf
    refine ⟨t,?_,h⟩
    exact ht.trans hbound

theorem actual_loop_bounded (pair a:Bool) (X B V l k weight:ℕ)
    (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (out:List Bool) (hN:0<N) (hNX:N≤X) (hB:B≤X)
    (hf:∀ j,occurrenceCount pre j+l≤B) (hk:k≤B+1) (hV:width N B≤V) (hw:weight<2^V)
    (W:ℕ) (hW:max R r+1≤W) (hJ:Bounded (initialJob T pre out) W)
    (hTmp:∀ j,((template pair B V l k weight T pre hR hr) j).length≤W):
    let rd:=rad pair R r
    let jobs:=actualJobs pair a B V l k weight T pre hR hr out
    let tmp:=template pair B V l k weight T pre hR hr
    let P:=RawScoreLoop.packetLimit (TwoWidthMajorant.base X+V)
    let J:=jobBound N r p (width N B) l (TwoTableRead.tableWire (TwoTableRead.sourceRows T)).length (prefixWire pre).length P
    let c:=LocalOdometer.capacity (LocalOdometer.initialState rd)
    ∃ t≤c*oneBound TwoFrameRearm.D (W+c*5*J) (max R r+1) J+1,
      Ticks (TM2.step (TwoTableLoop.machine pair a)) t
        (TwoTableLoop.cfg TwoTableLoop.start none (initialJob T pre out) tmp (LocalOdometer.initialState rd))
        ⟨none,none,TwoTableLoop.owners (jobs c) tmp (LocalOdometer.iterate (LocalOdometer.initialState rd) c)⟩ ∧
      Bounded (jobs c) (W+c*5*J):=by
  intro rd jobs tmp P J c
  have hU:∀ i,rd i≤max R r+1:=by intro i;fin_cases i <;> cases pair <;> simp [rd,rad] <;> omega
  exact encoded_bound pair a rd (rad_pos pair hR hr) (max R r+1) W J hU jobs tmp
    (fun n _=>actual_step_bounded pair a X B V l k weight T pre hR hr out hN hNX hB hf hk hV hw n)
    hW hJ hTmp
end SharpSparseBases.Algorithm.Binary.TwoLoopSourceClock
