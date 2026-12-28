import Forms

noncomputable section
namespace TM
open Matrix
open scoped ComplexOrder MatrixOrder
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

omit [DecidableEq ι] in
lemma vector_square (v w : Vec ι) (r : ℝ) :
    2*r*ip w v ≤ r^2 * ip v v + ip w w := by
  have hn := ip_nn (r • v - w)
  rw [minus,scale,flip _ v,minus,scale,flip (r • v - w) w,minus,scale,flip v w] at hn
  linarith only [hn]

lemma product_young {F G : Op ι} {a c : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : 0 ≤ a • (1 : Op ι) - F) (hg : 0 ≤ c • (1 : Op ι) - G)
    (hc : 0 < c) (d : ℝ) (v w : Vec ι) :
    2*d*ip v ((F*G) *ᵥ w) ≤ (d^2*a*c)*ip v (F *ᵥ v) + ip w (G *ᵥ w) := by
  have x := vector_square (F *ᵥ v) (G *ᵥ w) (d*c)
  rw [flip (G *ᵥ w),move hF.posSemidef.isHermitian,mulVec_mulVec] at x
  apply le_of_mul_le_mul_left _ hc
  linarith only [x,mul_le_mul_of_nonneg_left (sq_le hF hf v) (sq_nonneg (d*c)),sq_le hG hg w]

lemma spectral_transfer {A B H : Op ι} {a c : ℝ} (d : ℝ)
    (hac : 0 ≤ a) (hc : 0 ≤ c)
    (hA : 0 ≤ A) (hAB : 0 ≤ A*B) (hH : 0 ≤ H) (hAH : 0 ≤ c • A - H)
    (h : ∀ v w : Vec ι,
      2*d*ip v (H *ᵥ w) ≤ (d^2*a*c)*ip v (A *ᵥ v) + ip w (B *ᵥ w)) :
    0 ≤ (d^2*a*c) • (1 : Op ι) + A*B - (2*d) • H := by
  let L := (d^2*a*c) • (1 : Op ι) + A*B - (2*d) • H
  have hl : L.IsHermitian := by
    simp only [L,Matrix.IsHermitian,conjTranspose_sub,conjTranspose_add,
      conjTranspose_smul,star_trivial,conjTranspose_one,hH.posSemidef.isHermitian.eq,
      hAB.posSemidef.isHermitian.eq]
  refine spectrum_test hl ?_
  intro v r hv hev
  have z := ps hA v
  rcases z.eq_or_lt with h0|hp
  · have t := ps hAH v
    rw [sub_mulVec,smul_mulVec,minus,scale,← h0,mul_zero] at t
    have eq := congrArg (ip v) hev
    rw [sub_mulVec,add_mulVec,smul_mulVec,one_mulVec,smul_mulVec,minus,plus,
      scale,scale,scale,hv,mul_one,mul_one] at eq
    have hh : ip v (H *ᵥ v) = 0 := by linarith only [ps hH v,t]
    rw [← eq,hh,mul_zero,sub_zero]
    exact add_nonneg (by positivity) (ps hAB v)
  · apply le_of_mul_le_mul_right _ hp
    rw [zero_mul,flip v (A *ᵥ v),← scale,flip (A *ᵥ v),← hev,move hl]
    rw [sub_mulVec,add_mulVec,smul_mulVec,one_mulVec,smul_mulVec,minus,plus,
      scale,scale,← mulVec_mulVec,← move hA.posSemidef.isHermitian v (B *ᵥ A *ᵥ v)]
    exact sub_nonneg.mpr (h v (A *ᵥ v))

lemma diagonal_bound {F G : α → Op ι} {a c : ℝ} (d : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hF : ∀ i, 0 ≤ F i) (hG : ∀ i, 0 ≤ G i)
    (hf : ∀ i, 0 ≤ a • (1 : Op ι) - F i) (hg : ∀ i, 0 ≤ c • (1 : Op ι) - G i)
    (comm : ∀ i j, Commute (F i) (G j)) :
    0 ≤ (d^2*a*c) • (1 : Op ι) + (∑ i, F i)*(∑ j, G j) - (2*d) • (∑ i, F i * G i) := by
  have hA := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hF i)
  have hAB : 0 ≤ (∑ i, F i)*(∑ j, G j) := by
    rw [Matrix.sum_mul]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Matrix.mul_sum]
    exact Finset.sum_nonneg fun j _ =>
      Commute.mul_nonneg (hF i) (hG j) (comm i j)
  have hH : 0 ≤ ∑ i, F i * G i := Finset.sum_nonneg fun i _ =>
    Commute.mul_nonneg (hF i) (hG i) (comm i i)
  have bound : 0 ≤ c • (∑ i, F i) - ∑ i, F i * G i := by
    rw [Finset.smul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro i _
    have hp : Commute (F i) (c • (1 : Op ι) - G i) := by
      show F i * _ = _ * F i
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
        Matrix.one_mul,(comm i i).eq]
    simpa only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one] using
      Commute.mul_nonneg (hF i) (hg i) hp
  rcases hc.eq_or_lt with e|h
  · subst c
    rw [zero_smul,zero_sub,neg_nonneg] at bound
    rw [le_antisymm bound hH,smul_zero,sub_zero,mul_zero,zero_smul,zero_add]
    exact hAB
  refine spectral_transfer d ha hc hA hAB hH bound ?_
  intro v w
  simp only [sumip,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => product_young (hF i) (hG i) (hf i) (hg i) h d v w

end TM
end
