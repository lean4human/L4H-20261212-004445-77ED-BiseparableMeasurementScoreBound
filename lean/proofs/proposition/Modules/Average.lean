import Fibers

noncomputable section
namespace TM
open Finset
variable {n d : ℕ} [NeZero n] [NeZero d]

def hits (b : Word n d) (f : Play n d → ℝ) := ∑ p : Good b, f p.val

lemma hits_le (b : Word n d) {f : Play n d → ℝ} (h : ∀ p, 0 ≤ f p) :
    hits b f ≤ ∑ p, f p := by
  unfold hits
  rw [← sum_subtype (univ.filter fun p => win p = b) (by simp) f]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => h i)

lemma hits_const (b : Word n d) {f : Play n d → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ p, f p ≤ a) : hits b f ≤ (d:ℝ)^n * a := by
  have v := sum_le_sum (s:=univ) (fun p : Good b => fun _ => h p.val)
  rw [sum_const,card_univ,nsmul_eq_mul] at v
  exact v.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast count_good b) ha)

lemma group_hits (f : Word n d → Play n d → ℝ) :
    ∑ b, hits b (f b) = ∑ p, f (win p) p := by
  have e (b : Word n d) : hits b (f b) = ∑ p, if win p = b then f b p else 0 := by
    rw [hits,← sum_filter]
    exact (sum_subtype _ (by simp) _).symm
  simp only [e]
  rw [sum_comm]
  simp

lemma Cut.average (c : Cut n) (b : Word n d) (f : Play n d → ℝ)
    (hf : ∀ p, 0 ≤ f p) (a : ℝ) (ha : 0 ≤ a)
    (step : ∀ p : Play n d, 2*(d:ℝ)*(∑ z : Pair d, f (c.mix p z z)) ≤
      (d:ℝ)^2 * a + ∑ z : Pair d, ∑ w : Pair d, f (c.mix p z w)) :
    2*(d:ℝ)*hits b f ≤ (d:ℝ)^n * a + ∑ p, f p := by
  have h := sum_le_sum (s:=univ) (fun p : Good b => fun _ => step p.val)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_comm,
    sum_comm (f:=fun p : Good b => fun z : Pair d => ∑ w : Pair d, f (c.mix p.val z w))] at h
  have v := sum_le_sum (s:=univ) (fun z _ => c.sum_mixed b z f hf)
  have t := h.trans (add_le_add_right v _)
  have e : (Fintype.card (Pair d) : ℝ) = (d:ℝ)^2 := by
    simp [Pair,ZMod.card,pow_two]
  simp only [c.sum_diag b _ f,sum_const,card_univ,nsmul_eq_mul,e] at t
  have u : (Fintype.card (Good b):ℝ) ≤ (d:ℝ)^n := by exact_mod_cast count_good b
  have hd : 0 < d := NeZero.pos d
  have hp : 0 < (d:ℝ)^2 := by positivity
  apply le_of_mul_le_mul_left _ hp
  unfold hits
  linarith only [t,mul_le_mul_of_nonneg_right u (mul_nonneg hp.le ha)]

end TM
end
