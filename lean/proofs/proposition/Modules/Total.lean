import Average

noncomputable section
namespace TM
open Finset
variable {n d : ℕ} [NeZero n] [NeZero d]

lemma classical_part {D u t r m : ℝ} (hm : 1 ≤ m) (hu : u ≤ D) (ht : u ≤ D*t)
    (hr : u ≤ r) : 2*m*u ≤ D*t + r + 2*(m-1)*D := by
  linarith only [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hu),ht,hr]

lemma total_bound (k : ℕ) (s : Finset (Word n d)) (hk : k ≤ s.card)
    (f : Word n d → Play n d → ℝ) (w : Word n d → ℝ)
    (hw : ∑ b, w b = (d:ℝ)^n)
    (hf : ∀ p, ∑ b, f b p = 1)
    (h0 : ∀ b, hits b (f b) ≤ (d:ℝ)^n)
    (h1 : ∀ b, hits b (f b) ≤ (d:ℝ)^n * w b)
    (h2 : ∀ b, hits b (f b) ≤ ∑ p, f b p)
    (h3 : ∀ b ∈ s, 2*(d:ℝ)*hits b (f b) ≤ (d:ℝ)^n * w b + ∑ p, f b p) :
    (∑ p, f (win p) p) / (d:ℝ)^(2*n) ≤
      ((d:ℝ)^n - (k:ℝ) + (k:ℝ)/(d:ℝ)) / (d:ℝ)^n := by
  classical
  have hp : 0 < d := NeZero.pos d
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast hp
  let D := (d:ℝ)^n
  let r := 2*((d:ℝ)-1)*D
  have h (b : Word n d) : 2*(d:ℝ)*hits b (f b) ≤
      D * w b + (∑ p, f b p) + (if b ∈ sᶜ then r else 0) := by
    by_cases hb : b ∈ s
    · rw [ite_eq_right (by simpa using hb),add_zero]
      exact h3 b hb
    rw [ite_eq_left (mem_compl.mpr hb)]
    exact classical_part hd (h0 b) (h1 b) (h2 b)
  have total := sum_le_sum (s:=univ) fun b _ => h b
  have e : ∑ b, ∑ p, f b p = D*D := by
    rw [sum_comm]
    simp only [hf,sum_const,nsmul_eq_mul,mul_one,card_univ,Play,Fintype.card_prod,
      count_words,Nat.cast_mul,Nat.cast_pow,D]
  have comp : (sᶜ.card:ℝ) ≤ D-(k:ℝ) := by
    rw [le_sub_iff_add_le]
    have vt := card_add_card_compl s
    rw [count_words] at vt
    unfold D
    exact_mod_cast (show sᶜ.card + k ≤ d^n by omega)
  rw [← mul_sum,group_hits,sum_add_distrib,sum_add_distrib,← mul_sum,hw,e,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at total
  have hr : 0 ≤ r := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hd))
    (by unfold D; positivity)
  have bound := total.trans (add_le_add_right (mul_le_mul_of_nonneg_right comp hr) _)
  rw [Nat.mul_comm,pow_mul,sq]
  have dp : 0 < (d:ℝ) := by positivity
  have ds : 0 < D := by unfold D; positivity
  change _ / (D*D) ≤ (D - (k:ℝ) + (k:ℝ)/d) / D
  rw [div_le_div_iff₀ (mul_pos ds ds) ds,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ds.le
  apply le_of_mul_le_mul_left _ dp
  rw [← mul_assoc,mul_add,mul_div_cancel₀ _ dp.ne']
  unfold r D at bound
  unfold D
  linarith only [bound]

end TM
end
