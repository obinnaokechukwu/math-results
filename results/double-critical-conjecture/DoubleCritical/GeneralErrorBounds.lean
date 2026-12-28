module

public import DoubleCritical.GeneralParameterEnvelope
import Mathlib.Tactic.Ring

/-! # General marked-data arithmetic for (9), (10), (11), (13).
All comparisons are cross-multiplied natural-number inequalities.
Use the common margin m,P,1+q≤2^(d/8), choose d≥204+h, and compare
numerators and denominators with symbolic powers of two. -/

@[expose] public section
namespace DoubleCritical.ExplicitGrowth

noncomputable def nGeneral (d : ℕ) : ℕ := 3*pGeneral d*mGeneral d

theorem p_general_upper (d : ℕ) : pGeneral d≤2^(2*d) := by
  calc
    _ ≤ (4:ℕ)^(d-1) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*(d-1)) := by rw [pow_mul]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem p_general_lower (d : ℕ) (hd : 1≤d) : 2^d≤2*pGeneral d := by
  have hc : 2^(d-1)≤3^(d-1) := Nat.pow_le_pow_left (by decide) _
  calc
    _ = 2^(d-1)*2 := by rw [←pow_succ]; congr 1; omega
    _ ≤ 3^(d-1)*2 := Nat.mul_le_mul_right _ hc
    _ = _ := by unfold pGeneral; ring

theorem s_general_upper (d : ℕ) : sGeneral d≤2^(2*d+4) := by
  unfold sGeneral
  calc
    _ ≤ 16*2^(2*d) := Nat.mul_le_mul (by decide) (p_general_upper d)
    _ = _ := by rw [pow_add]; ring

theorem n_general_upper (d : ℕ) (hm : mGeneral d≤2^(d/8)) :
    nGeneral d≤2^(2*d+d/8+2) := by
  unfold nGeneral
  calc
    _ ≤ 4*2^(2*d)*2^(d/8) := Nat.mul_le_mul
      (Nat.mul_le_mul (by decide) (p_general_upper d)) hm
    _ = _ := by rw [pow_add,pow_add]; ring

/-- Formula (9). -/
theorem general_bound9 (d : ℕ) (hd : 8≤d)
    (hP : PGeneral d≤2^(d/8)) (hq : 1+qGeneral d≤2^(d/8)) :
    16*PGeneral d*sGeneral d*(1+qGeneral d)*2<2^(qGeneral d) := by
  calc
    _ ≤ 16*2^(d/8)*2^(2*d+4)*2^(d/8)*2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hP) (s_general_upper d)) hq)
    _ = 2^(2*d+2*(d/8)+9) := by
      change 2^4*2^(d/8)*2^(2*d+4)*2^(d/8)*2^1=_
      simp only [←pow_add]
      congr 1
      omega
    _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold qGeneral; omega)

/-- Formula (10). -/
theorem general_bound10 (d : ℕ) (hd : 8≤d)
    (hm : mGeneral d≤2^(d/8)) (hP : PGeneral d≤2^(d/8)) :
    16*nGeneral d*sGeneral d*PGeneral d*(mGeneral d*PGeneral d)^32 < (2*pGeneral d)^32 := by
  have hmp : mGeneral d*PGeneral d≤2^(2*(d/8)) := by
    rw [Nat.two_mul,pow_add]; exact Nat.mul_le_mul hm hP
  calc
    _ ≤ 16*2^(2*d+d/8+2)*2^(2*d+4)*2^(d/8)*(2^(2*(d/8)):ℕ)^32 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (n_general_upper d hm)) (s_general_upper d)) hP)
        (Nat.pow_le_pow_left hmp _)
    _ = 2^(4*d+66*(d/8)+10) := by
      rw [show (16:ℕ)=2^4 from rfl,←pow_mul]
      simp only [←pow_add]
      congr 1
      omega
    _ < 2^(d*32) := Nat.pow_lt_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left (p_general_lower d (by omega)) _

set_option exponentiation.threshold 640 in
/-- Formula (11). -/
theorem general_bound11 (d : ℕ) (hd : 128≤d)
    (hm : mGeneral d≤2^(d/8)) (hP : PGeneral d≤2^(d/8)) :
    16*nGeneral d^200*(200*PGeneral d)^640 < (2*pGeneral d)^640 := by
  have hP200 : 200*PGeneral d≤2^(8+d/8) := by
    rw [pow_add]; exact Nat.mul_le_mul (by decide) hP
  calc
    _ ≤ 16*(2^(2*d+d/8+2):ℕ)^200*(2^(8+d/8):ℕ)^640 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (n_general_upper d hm) _))
        (Nat.pow_le_pow_left hP200 _)
    _ = 2^(400*d+840*(d/8)+5524) := by
      rw [show (16:ℕ)=2^4 from rfl,←pow_mul,←pow_mul]
      simp only [←pow_add]
      congr 1
      omega
    _ < 2^(d*640) := Nat.pow_lt_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left (p_general_lower d (by omega)) _

noncomputable def generalBracketNum (d : ℕ) : ℕ :=
    sGeneral d*(1+sGeneral d*PGeneral d)*2^(qGeneral d)
noncomputable def generalBracketDen (d h : ℕ) : ℕ :=
    12^(qGeneral d-200-h)

theorem general_list_base_upper (d : ℕ) (hP : PGeneral d≤2^(d/8)) :
    1+sGeneral d*PGeneral d≤2^(2*d+d/8+5) := by
  have hp : sGeneral d*PGeneral d≤2^(2*d+4)*2^(d/8) := Nat.mul_le_mul (s_general_upper d) hP
  have hpos : 1≤2^(2*d+4)*2^(d/8) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  calc
    _ ≤ (2^(2*d+4)*2^(d/8))*2 := by omega
    _ = _ := by
      change (2^(2*d+4)*2^(d/8))*2^1=2^(2*d+d/8+5)
      simp only [←pow_add]
      congr 1
      omega

theorem general_bracket_num_upper (d : ℕ) (hP : PGeneral d≤2^(d/8)) :
    generalBracketNum d≤2^(9*d+d/8+9) := by
  unfold generalBracketNum
  calc
    _ ≤ 2^(2*d+4)*2^(2*d+d/8+5)*2^(qGeneral d) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (s_general_upper d) (general_list_base_upper d hP))
    _ = _ := by
      simp only [←pow_add,qGeneral]
      congr 1
      omega

/-- Sufficient strict inequality for the geometric estimate (13). It
implies both x<1 and 16P*x/(1−x)<1 for x=num/den. -/
theorem general_bound13 (d h : ℕ) (hd : 204+h≤d) (hP : PGeneral d≤2^(d/8)) :
    generalBracketNum d<generalBracketDen d h ∧
      16*PGeneral d*generalBracketNum d<generalBracketDen d h-generalBracketNum d := by
  have hpos : 1≤(16:ℕ)*2^(d/8) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hp : 16*PGeneral d+1≤2^(d/8+5) := by
    have he := Nat.mul_le_mul_left 16 hP
    rw [pow_add]
    change 16*PGeneral d+1≤2^(d/8)*32
    omega
  have hh : (16*PGeneral d+1)*generalBracketNum d<generalBracketDen d h := by
    calc
      _ ≤ 2^(d/8+5)*2^(9*d+d/8+9) := Nat.mul_le_mul hp (general_bracket_num_upper d hP)
      _ = 2^(9*d+2*(d/8)+14) := by rw [←pow_add]; congr 1; omega
      _ < 2^(3*(qGeneral d-200-h)) := Nat.pow_lt_pow_right (by decide) (by unfold qGeneral; omega)
      _ ≤ _ := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by decide : (2:ℕ)^3≤12) _
  unfold generalBracketDen at hh ⊢
  rw [Nat.add_mul,one_mul] at hh
  exact ⟨by omega,by omega⟩

end DoubleCritical.ExplicitGrowth
