module
public import WindowTexActualSelectedLaneSuffixMeasuredAssemblyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texActualInitialLaneNamedSuffixPositiveMaterial (P : TexActualSelectedLaneSuffixClocksMaterial)
    (pos : 0<P.reach) :
    0<((P.reach+(P.reflect+P.broadcast))+(P.cleanup+((P.sign+P.high)+P.advance)))+
      (P.incoming+((P.clear+P.stage)+P.back)) := by omega

theorem texActualInitialLaneNamedPaidClockMaterial (P : TexActualSelectedLaneSuffixClocksMaterial)
    (orderPaid K k L : Nat)
    (o : orderPaid≤8*L) (r : P.reach≤(k+10+7)*L) (f : P.reflect≤(K+12)*L)
    (b : P.broadcast≤(2*K+4)*L) (c : P.cleanup≤(K+1)*L) (s : P.sign≤(k+10+k+13)*L)
    (h : P.high≤(k+11)*L) (a : P.advance≤(K+1)*L) (i : P.incoming≤(K+12)*L)
    (cl : P.clear≤(K+10)*L) (st : P.stage≤26*L) (ba : P.back≤9*L) :
    orderPaid+(((P.reach+(P.reflect+P.broadcast))+(P.cleanup+((P.sign+P.high)+P.advance)))+
      (P.incoming+((P.clear+P.stage)+P.back)))≤(7*K+2*(k+10)+2*k+114)*L := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *
  omega

end TwoTapes.Physical.Preparation
