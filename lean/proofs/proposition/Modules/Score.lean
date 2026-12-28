import Coupling
import Total

noncomputable section
namespace TM
open Matrix Finset
open scoped ComplexOrder MatrixOrder
variable {n d : ℕ} [NeZero d] {h : Fin n → ℕ}

lemma outcome_nn (K : Enc h d) {ρ : Op (Input h)} (hr : 0 ≤ ρ)
    {M : Op (Word n d)} (hm : 0 ≤ M) (p : Play n d) : 0 ≤ outcome K ρ M p :=
  tr_mul_nn ((joint (localMap K p)).push_nn hr) hm

lemma outcome_tr (K : Enc h d) {ρ : Op (Input h)} (hr : 0 ≤ ρ) (ht : tr ρ = 1)
    {M : Op (Word n d)} (hm : 0 ≤ M) (p : Play n d) : outcome K ρ M p ≤ tr M := by
  have v := tr_mul_nn ((joint (localMap K p)).push_nn hr) (tr_bound hm)
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,tr,trace_sub,Complex.sub_re,
    trace_smul,Complex.smul_re,smul_eq_mul] at v
  have ht' := ((joint (localMap K p)).trace ρ).trans ht
  unfold tr at ht'
  rw [ht',mul_one] at v
  exact sub_nonneg.mp v

lemma outcome_add {α : Type} [Fintype α] (K : Enc h d) (ρ : Op (Input h))
    (M : α → Op (Word n d)) (p : Play n d) :
    outcome K ρ (∑ i, M i) p = ∑ i, outcome K ρ (M i) p := by
  simp only [outcome,tr,Matrix.mul_sum,trace_sum,Complex.re_sum]

variable [NeZero n]

def Certified (K : Enc h d) (ρ : Op (Input h)) (b : Word n d) (M : Op (Word n d)) :=
  2*(d:ℝ)*hits b (outcome K ρ M) ≤ (d:ℝ)^n * tr M + ∑ p, outcome K ρ M p

lemma certified_cut (K : Enc h d) {ρ : Op (Input h)} (hr : 0 ≤ ρ) (ht : tr ρ = 1)
    (b : Word n d) (S : Finset (Fin n)) (hs : S.Nonempty) (hc : ∃ i, i ∉ S)
    {P : Op (Cut.L S → ZMod d)} {Q : Op (Cut.R S → ZMod d)} (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    Certified K ρ b (Cut.combine S P Q) := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := hc
  let c : Cut n := ⟨S,i,j,hi,hj⟩
  have hm : 0 ≤ Cut.combine S P Q :=
    pack_nn (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => ZMod d)) hp hq
  exact c.average b _ (outcome_nn K hr hm) _ (tr_nn hm) (c.at_play K hr ht hp hq)

lemma certified_sum {α : Type} [Fintype α] {K : Enc h d} {ρ : Op (Input h)}
    {b : Word n d} (M : α → Op (Word n d)) (hc : ∀ i, Certified K ρ b (M i)) :
    Certified K ρ b (∑ i, M i) := by
  have v := sum_le_sum (s:=univ) (fun i _ => hc i)
  unfold Certified hits at v ⊢
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,sum_comm,
    sum_comm (f:=fun i p => outcome K ρ (M i) p)] at v
  simp only [outcome_add,tr,trace_sum,Complex.re_sum]
  exact v

theorem game_bound (K : Enc h d) {ρ : Op (Input h)} (hr : 0 ≤ ρ) (ht : tr ρ = 1)
    (M : Word n d → Op (Word n d)) (hm : ∀ b, 0 ≤ M b) (hs : ∑ b, M b = 1)
    (k : ℕ) (s : Finset (Word n d)) (hk : k ≤ s.card)
    (hc : ∀ b ∈ s, Certified K ρ b (M b)) :
    (∑ x, ∑ y, outcome K ρ (M (win (x,y))) (x,y)) / (d:ℝ)^(2*n) ≤
      ((d:ℝ)^n - (k:ℝ) + (k:ℝ)/(d:ℝ)) / (d:ℝ)^n := by
  have hw : ∑ b, tr (M b) = (d:ℝ)^n := by
    unfold tr
    rw [← Complex.re_sum,← trace_sum,hs,trace_one,count_words]
    rw [Complex.natCast_re,Nat.cast_pow]
  have hf (p : Play n d) : ∑ b, outcome K ρ (M b) p = 1 := by
    rw [← outcome_add,hs,outcome,Matrix.mul_one,message,Channel.trace,ht]
  have h0 (b : Word n d) : hits b (outcome K ρ (M b)) ≤ (d:ℝ)^n := by
    have u (p : Play n d) : outcome K ρ (M b) p ≤ 1 :=
      (single_le_sum (f:=fun a => outcome K ρ (M a) p)
        (fun a _ => outcome_nn K hr (hm a) p) (mem_univ b)).trans (hf p).le
    simpa only [mul_one] using hits_const b zero_le_one u
  have t := total_bound k s hk (fun b => outcome K ρ (M b)) (fun b => tr (M b)) hw hf
    h0 (fun b => hits_const b (tr_nn (hm b)) (outcome_tr K hr ht (hm b)))
    (fun b => hits_le b (outcome_nn K hr (hm b))) hc
  rw [Fintype.sum_prod_type] at t
  exact t
end TM
end
