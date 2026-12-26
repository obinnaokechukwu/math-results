module
public import SharpSparseBases.WeightedCost
public import SharpSparseBases.WeightedCoverAssembly

@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic

noncomputable def charge (m h:ℕ) (c J L:ℝ) (i:ℕ) :=
  c*(J+h*Real.log ((m:ℝ)/(max 1 (min i m):ℕ)))/L

theorem charge_nonneg {m h:ℕ} {c J L:ℝ} (hm:0<m) (hc:0≤c) (hJ:0≤J) (hL:0<L) :
    ∀i,0≤charge m h c J L i := by
  intro i
  unfold charge
  have hden : 0<((max 1 (min i m):ℕ):ℝ) := by positivity
  have hle : max 1 (min i m)≤m := by omega
  have hl : 0≤Real.log ((m:ℝ)/(max 1 (min i m):ℕ)) :=
    Real.log_nonneg ((le_div_iff₀ hden).mpr (by simpa using (show ((max 1 (min i m):ℕ):ℝ)≤m by exact_mod_cast hle)))
  positivity

theorem charge_antitone {m h:ℕ} {c J L:ℝ} (hm:0<m) (hc:0≤c) (hL:0<L) :
    Antitone (charge m h c J L) := by
  intro i j hij
  unfold charge
  have hi:0<((max 1 (min i m):ℕ):ℝ):=by positivity
  have hd : (max 1 (min i m):ℕ)≤max 1 (min j m) := by omega
  have hl := Real.log_le_log (show 0<(m:ℝ)/(max 1 (min j m):ℕ) by positivity)
    (div_le_div_of_nonneg_left (show 0≤(m:ℝ) by positivity) hi (by exact_mod_cast hd))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg h)) J) hc) hL.le

theorem charge_eq {m h i:ℕ} {c J L:ℝ} (hi : 0 < i) (him:i≤m) :
    charge m h c J L i=c*(J+h*Real.log ((m:ℝ)/i))/L := by
  unfold charge
  rw [min_eq_left him,max_eq_right (by omega)]

theorem charge_sum {m h:ℕ} {c J L:ℝ} (hc:0≤c) (hL:0<L) :
    ∑ i∈Finset.range m,charge m h c J L (i+1)≤c*(m:ℝ)*(J+h)/L := by
  have hh (i:ℕ) (hi:i∈Finset.range m) : charge m h c J L (i+1)=c*(J+h*Real.log ((m:ℝ)/(i+1:ℕ)))/L :=
    charge_eq (i:=i+1) (by omega) (by have := Finset.mem_range.mp hi;omega)
  rw [Finset.sum_congr rfl hh,←Finset.sum_div,←Finset.mul_sum]
  have hs : (∑ i∈Finset.range m, (J+(h:ℝ)*Real.log ((m:ℝ)/(i+1:ℕ))))≤(m:ℝ)*(J+h) := by
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_range]
    have hlog := log_telescope_range m
    push_cast at *
    nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg h)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hc) hL.le).trans_eq (by ring)

theorem cutoff_cost {m:ℕ} {W L:ℝ} (hW:0<W) (hL:0<L) (h:ℕ) :
    ((⌊(m:ℝ)/(W*L^2)⌋₊:ℕ):ℝ)*h*W≤(h:ℝ)*m/L^2 := by
  have hh:=Nat.floor_le (show 0≤(m:ℝ)/(W*L^2) by positivity)
  calc
    _ ≤ ((m:ℝ)/(W*L^2))*h*W := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg h)) hW.le
    _ = _ := by field_simp [hW.ne',hL.ne']

end SharpSparseBases.WeightedAsymptotic
