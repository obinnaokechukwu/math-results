module

public import WindowTexActualRootFreshGuideCoreMaterial

public section

namespace TwoTapes.Physical.Preparation

variable {b rawCount dataCount : Nat} (G : TexActualRootFreshGuideCodecMaterial b rawCount dataCount)

inductive TexActualRootFreshGuideClockCaseMaterial (N t : Nat) : Prop where
  | paint (p : Fin 4) (i : Nat) (hi : i<N) (clock : t=2*p.val*N+i)
  | back (p : Fin 3) (r : Nat) (hr : r<N) (clock : t=(2*p.val+1)*N+r)
  | stamp (clock : t=7*N)
  | rewind (r : Nat) (hr : r≤4*N) (clock : t=7*N+1+r)

theorem texActualRootFreshGuideClockCoverMaterial (N t : Nat) (ht : t<11*N+2) : TexActualRootFreshGuideClockCaseMaterial N t := by
  by_cases h0 : t<N
  · apply TexActualRootFreshGuideClockCaseMaterial.paint 0 t h0
    change t=2*0*N+t
    omega
  by_cases h1 : t<2*N
  · have hr : t-N<N := by omega
    apply TexActualRootFreshGuideClockCaseMaterial.back 0 (t-N) hr
    change t=(2*0+1)*N+(t-N)
    omega
  by_cases h2 : t<3*N
  · have hi : t-2*N<N := by omega
    apply TexActualRootFreshGuideClockCaseMaterial.paint 1 (t-2*N) hi
    change t=2*1*N+(t-2*N)
    omega
  by_cases h3 : t<4*N
  · have hr : t-3*N<N := by omega
    apply TexActualRootFreshGuideClockCaseMaterial.back 1 (t-3*N) hr
    change t=(2*1+1)*N+(t-3*N)
    omega
  by_cases h4 : t<5*N
  · have hi : t-4*N<N := by omega
    apply TexActualRootFreshGuideClockCaseMaterial.paint 2 (t-4*N) hi
    change t=2*2*N+(t-4*N)
    omega
  by_cases h5 : t<6*N
  · have hr : t-5*N<N := by omega
    apply TexActualRootFreshGuideClockCaseMaterial.back 2 (t-5*N) hr
    change t=(2*2+1)*N+(t-5*N)
    omega
  by_cases h6 : t<7*N
  · have hi : t-6*N<N := by omega
    apply TexActualRootFreshGuideClockCaseMaterial.paint 3 (t-6*N) hi
    change t=2*3*N+(t-6*N)
    omega
  by_cases h7 : t=7*N
  · exact TexActualRootFreshGuideClockCaseMaterial.stamp h7
  have hr : t-(7*N+1)≤4*N := by omega
  apply TexActualRootFreshGuideClockCaseMaterial.rewind (t-(7*N+1)) hr
  omega

end TwoTapes.Physical.Preparation
